/-!
# TxReader.Input

Hex and base64 text into bytes, for the command line. Strict: a character that does not belong is an error.
-/

set_option autoImplicit false

namespace TxReader

def hexValue? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def fromHex : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest => do
    let x ← hexValue? a
    let y ← hexValue? b
    let more ← fromHex rest
    some (UInt8.ofNat (16 * x + y) :: more)
  | _ => none

def base64Value? (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c = '+' then some 62
  else if c = '/' then some 63
  else none

def fromBase64 : List Char → Option (List UInt8)
  | [] => some []
  | [a, b, '=', '='] => do
    let n := 64 * (← base64Value? a) + (← base64Value? b)
    if n % 16 = 0 then some [UInt8.ofNat (n / 16)] else none
  | [a, b, c, '='] => do
    let n := 64 * (64 * (← base64Value? a) + (← base64Value? b)) + (← base64Value? c)
    if n % 4 = 0 then some [UInt8.ofNat (n / 1024), UInt8.ofNat (n / 4 % 256)] else none
  | a :: b :: c :: d :: rest => do
    let n := 64 * (64 * (64 * (← base64Value? a) + (← base64Value? b)) + (← base64Value? c)) + (← base64Value? d)
    let more ← fromBase64 rest
    some (UInt8.ofNat (n / 65536) :: UInt8.ofNat (n / 256 % 256) :: UInt8.ofNat (n % 256) :: more)
  | _ => none

/-- Hex if every character is a hex digit, base64 otherwise. -/
def fromText (text : String) : Option (List UInt8) :=
  let chars := text.toList
  if chars.all fun c => (hexValue? c).isSome then fromHex chars else fromBase64 chars

end TxReader
