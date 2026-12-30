import TxReader.Text
import TxReader.Input

/-!
# TxReader.Tool

From the text that a person gives to the lines that a person reads, in one function: `answer`. The command line tool
(`Main.lean`) and the web page (`web/WebReader.lean`) both only call it and show what it returns, so they cannot differ in
what they accept or in what they say.
-/

set_option autoImplicit false

namespace TxReader

/-- How the bytes are written. -/
inductive Form where
  /-- Not said: hex if every character is a hex digit, base64 otherwise. -/
  | seen
  | hex
  | base64
deriving DecidableEq, Repr

inductive Answer where
  /-- The bytes were read. `title` says what it is, `lines` is the screen. -/
  | read (title : String) (understood : Bool) (lines : List String)
  /-- They are not a transaction (or not a message) that this library accepts. -/
  | refused (why : Problem)
  /-- The text is neither hex nor base64. -/
  | notText
  /-- There is no text. -/
  | empty
deriving DecidableEq, Repr

/-- Two digits for a byte: anything longer cannot be a transaction, and is not even decoded. -/
def maxText : Nat := 2 * maxSizeV1

/-- One more character of the text. Remembers the last one first, and none after `maxText + 1`. -/
def keep (s : Nat × List Char) (c : Char) : Nat × List Char :=
  if c.isWhitespace ∨ maxText < s.1 then s else (s.1 + 1, c :: s.2)

/-- The characters that are not white space, or `none` if there are more than `maxText` (`stripped_eq`). Goes through the text
once and never holds more than that many of them, however long the text is. -/
def stripped (raw : String) : Option (List Char) :=
  let s := raw.foldl keep (0, [])
  if maxText < s.1 then none else some s.2.reverse

def decode : Form → List Char → Option Bytes
  | .seen, text => fromText (String.ofList text)
  | .hex, text => fromHex text
  | .base64, text => fromBase64 text

def title (what : String) (size : Nat) (m : Message) : String :=
  let kind := match m.version with | .legacy => "legacy" | .v0 => "version 0" | .v1 _ => "version 1"
  s!"{what}, {kind}, {size} bytes"

def shown (what : String) (size : Nat) (m : Message) : Answer :=
  let screen := say m
  .read (title what size m) screen.allUnderstood screen.text

/-- Reads `raw`: a whole transaction, or with `messageOnly` only its message, the part that is signed.

A message can be built so that its own bytes are also a whole transaction, with another, harmless message inside. A wallet signs the
one, and the other would be shown here. So bytes that can be read in both ways are refused, unless the caller said that they are a
message (`OneReading`). -/
def answer (messageOnly : Bool) (form : Form) (raw : String) : Answer :=
  match stripped raw with
  | none => .refused .tooLong
  | some text =>
    match decode form text with
    | none => .notText
    | some [] => .empty
    | some b =>
      if messageOnly then
        match parse b with
        | .ok m => shown "Message" b.length m
        | .error p => .refused p
      else
        match parseTransaction b with
        | .ok t =>
          match parse b with
          | .ok _ => .refused .twoReadings
          | .error _ => shown "Transaction" b.length t.message
        | .error p => .refused p

def notTextMessage : String := "This is neither hex nor base64."

/-- What the command line tool prints for an answer (standard output, standard error) and the number it ends with. -/
def Answer.printed (usage : String) : Answer → String × String × UInt32
  | .read title understood lines => (String.join ((title :: lines).map (· ++ "\n")), "", if understood then 0 else 3)
  | .refused why => (s!"REFUSED: {why.text}\n", "", 1)
  | .notText => ("", notTextMessage ++ "\n", 2)
  | .empty => ("", usage ++ "\n", 2)

/-! ## `stripped` is what it says -/

private theorem keep_fold (l : List Char) (n : Nat) (acc : List Char) :
    l.foldl keep (n, acc) =
      let kept := (l.filter (!·.isWhitespace)).take (maxText + 1 - n)
      (n + kept.length, kept.reverse ++ acc) := by
  induction l generalizing n acc with
  | nil => simp
  | cons c l ih =>
    by_cases hc : c.isWhitespace = true
    · simp [keep, hc, ih]
    · by_cases hn : maxText < n
      · have h0 : maxText + 1 - n = 0 := by omega
        simp [keep, hc, hn, ih, h0]
      · have h1 : maxText + 1 - n = (maxText + 1 - (n + 1)) + 1 := by omega
        simp [keep, hc, hn, ih, h1]
        omega

theorem stripped_eq (raw : String) :
    stripped raw =
      let text := raw.toList.filter (!·.isWhitespace)
      if text.length > maxText then none else some text := by
  simp only [stripped, String.foldl_eq_foldl_toList, keep_fold]
  generalize raw.toList.filter (!·.isWhitespace) = text
  by_cases h : text.length > maxText
  · simp [h, List.length_take]; omega
  · have ht : text.take (maxText + 1) = text := List.take_of_length_le (by omega)
    simp [h, ht]

end TxReader
