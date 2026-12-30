import TxReader.Parse
import TxReader.Say

/-!
# TxReader.Text

The screen as text. The first line always says whether everything was understood.
-/

set_option autoImplicit false

namespace TxReader

/-! ## Addresses -/

/-- The digits of Bitcoin's and Solana's base 58. -/
def alphabet : List Char := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

/-- The digits of `v` in base 58, highest first, put in front of `tail`. `steps` is an upper bound for their number. -/
def digits58 : (steps : Nat) → (v : Nat) → (tail : List Nat) → List Nat
  | 0, _, tail => tail
  | n + 1, v, tail => if v = 0 then tail else digits58 n (v / 58) (v % 58 :: tail)

/-- Bytes as a number, highest byte first. -/
def ofBigEndian (b : Bytes) : Nat := b.foldl (fun n x => 256 * n + x.toNat) 0

/-- The usual text of an address: base 58, with a `1` for each zero byte at the start. -/
def addressChars (key : Bytes) : List Char :=
  (List.replicate (key.takeWhile (· = 0)).length 0 ++ digits58 (2 * key.length) (ofBigEndian key) []).map
    fun d => alphabet.getD d '?'

def address (key : Bytes) : String := String.ofList (addressChars key)

/-! ## Numbers and bytes -/

/-- `amount` divided by ten to the `decimals`, without rounding: `1500000` with 6 decimals is `1.5`. -/
def decimal (amount decimals : Nat) : String :=
  let whole := toString (amount / 10 ^ decimals)
  let digits := (toString (amount % 10 ^ decimals)).toList
  let fraction := List.replicate (decimals - digits.length) '0' ++ digits
  let shown := (fraction.reverse.dropWhile (· = '0')).reverse
  if decimals = 0 ∨ shown = [] then whole else whole ++ "." ++ String.ofList shown

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '?'

def hex (b : Bytes) : String :=
  String.ofList (b.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])

/-! ## Lines -/

def Place.text : Place → String
  | .listed key => address key
  | .inTable table entry => s!"entry {entry} of table {address table} (its address is not in the message)"
  | .missing index => s!"position {index}, which does not exist"

def Account.text (a : Account) : String :=
  let roles := (if a.signs then ["signs"] else []) ++ (if a.writable then ["may be changed"] else [])
  a.place.text ++ if roles = [] then "" else " (" ++ ", ".intercalate roles ++ ")"

def TokenProgram.text : TokenProgram → String
  | .splToken => "SPL Token"
  | .token2022 => "Token-2022"

/-- What `CloseAccount` can close: with Token-2022 also a mint. -/
def TokenProgram.closes : TokenProgram → String
  | .splToken => "token account"
  | .token2022 => "token account or mint"

/-- A Token-2022 mint can have a fee that the receiver does not get. -/
def TokenProgram.fee : TokenProgram → String
  | .splToken => ""
  | .token2022 => "; the token may take a fee from this"

def Authority.text : Authority → String
  | .mint => "the right to mint"
  | .freeze => "the right to freeze"
  | .owner => "the ownership"
  | .close => "the right to close"

def Action.text : Action → String
  | .sendSol source receiver lamports =>
    s!"Send {decimal lamports.toNat 9} SOL ({lamports} lamports) from {address source} to {address receiver}"
  | .sendToken p source receiver authority amount =>
    s!"Send {amount} units of a token that the message does not name from token account {address source} to token account {address receiver}, by authority of {address authority} ({p.text})"
  | .sendTokenChecked p source mint receiver authority amount decimals =>
    s!"Send {decimal amount.toNat decimals.toNat} of token {address mint} ({amount} units, {decimals} decimals) from token account {address source} to token account {address receiver}, by authority of {address authority} ({p.text}{p.fee})"
  | .approve p source delegate authority amount =>
    s!"Allow {address delegate} to take up to {amount} units from token account {address source}, by authority of {address authority} ({p.text})"
  | .setAuthority p target current kind (some new) =>
    s!"Give {kind.text} of {address target} to {address new}, by authority of {address current} ({p.text})"
  | .setAuthority p target current .close none =>
    s!"Cancel the separate right to close token account {address target}, so that its owner has it again, by authority of {address current} ({p.text})"
  | .setAuthority p target current kind none =>
    s!"Give up {kind.text} of {address target} for ever, by authority of {address current} ({p.text})"
  | .closeAccount p target receiver authority =>
    s!"Close {p.closes} {address target} and send its SOL to {address receiver}, by authority of {address authority} ({p.text})"
  | .createTokenAccount p how payer account owner mint =>
    s!"Create token account {address account} of {address owner} for token {address mint}{if how = .ifMissing then " if it does not exist" else ""}, paid by {address payer} ({p.text})"
  | .computeUnitLimit units => s!"Set the limit of compute units to {units}"
  | .computeUnitPrice price => s!"Set the priority fee to {price} millionths of a lamport per compute unit"
  | .heapSize bytes => s!"Ask for {bytes} bytes of working memory"
  | .loadedDataLimit bytes => s!"Set the limit of loaded account data to {bytes} bytes"

def Reason.text : Reason → String
  | .unknownProgram => "unknown program"
  | .accountFromTable => "an account comes from a look-up table"
  | .unknownInstruction => "unknown instruction of a known program"

/-- Said of an action whose fee or limit does not count in this version. -/
def ignoredText : String := " (SETS NOTHING: in version 1 only the settings above count)"

def Line.text (version : Version) : Line → List String
  | .understood a => [a.text ++ if a.ignored version then ignoredText else ""]
  | .notUnderstood why program named data =>
    [s!"NOT UNDERSTOOD ({why.text}): program {program.place.text}, accounts: {named.length}, bytes of data: {data.length}"]
      ++ named.map (fun a => "     account " ++ a.text)
      ++ [s!"     data {if data = [] then "(none)" else hex data}"]

/-- Puts the number of the instruction in front of its first line. -/
def numbered (version : Version) (n : Nat) (line : Line) : List String :=
  match line.text version with
  | [] => []
  | first :: more => s!"{n + 1}. {first}" :: more

def warning : String := "WARNING: this transaction does something that is NOT UNDERSTOOD here"
def allClear : String := "Every instruction was understood"

/-! ## The settings of version 1 -/

def priorityFeeText : Option UInt64 → String
  | none => "Priority fee: not set, so 0"
  | some fee => s!"Priority fee: {decimal fee.toNat 9} SOL ({fee} lamports) for the whole transaction"

def computeUnitText : Option UInt32 → String
  | none => "Limit of compute units: not set, so 0"
  | some units => s!"Limit of compute units: {units}"

def loadedDataText : Option UInt32 → String
  | none => "Limit of loaded account data: not set, so 0"
  | some bytes => s!"Limit of loaded account data: {bytes} bytes"

def heapSizeText : Option UInt32 → String
  | none => "Working memory: not set, so 32768 bytes"
  | some bytes => s!"Working memory: {bytes} bytes"

/-- The priority fee of a legacy or version 0 transaction, in SOL and not only as a price. -/
def PriorityFee.text : PriorityFee → String
  | .notSet => priorityFeeText none
  | .atMost lamports true => s!"Priority fee: at most {decimal lamports 9} SOL ({lamports} lamports), the price times the compute units that it may use"
  | .atMost lamports false =>
    s!"Priority fee: at most {decimal lamports 9} SOL ({lamports} lamports), the price times {mostUnits} compute units, because no limit is set"
  | .notKnown => "Priority fee: NOT KNOWN, because an instruction of the compute budget program is not understood"

/-- One line for each setting of version 1, also for one that the message does not set. Before version 1 there is only the priority
fee, and it follows from the instructions. -/
def Version.settings (lines : List TxReader.Line) : Version → List String
  | .legacy => [(TxReader.priorityFee lines).text]
  | .v0 => [(TxReader.priorityFee lines).text]
  | .v1 c => [priorityFeeText c.priorityFee, computeUnitText c.computeUnitLimit, loadedDataText c.loadedDataLimit,
      heapSizeText c.heapSize]

/-- The lines above the instructions. -/
def Screen.head (s : Screen) : List String :=
  (if s.allUnderstood then allClear else warning)
    :: s!"Instructions: {s.lines.length}"
    :: s.signers.map (fun a => "Signer: " ++ a.text)
    ++ (s.payer.toList.map fun a => "Fee paid by: " ++ a.place.text)
    ++ s.version.settings s.lines

def Screen.text (s : Screen) : List String := s.head ++ (s.lines.mapIdx (numbered s.version)).flatten

def Problem.text : Problem → String
  | .tooLong => "longer than a transaction may be (with its signatures 1232 bytes, or 4096 in version 1)"
  | .endsEarly => "the bytes end in the middle of something"
  | .leftOver => "bytes are left over after the end"
  | .lengthNotShortest => "a length is not written in its shortest form"
  | .lengthTooLarge => "a length is too large"
  | .unknownVersion => "not a legacy message, and not version 0 or 1"
  | .unknownSetting => "a setting that is not known here"
  | .halfPriorityFee => "only half of a priority fee"
  | .noPayer => "no writable signer to pay the fee"
  | .headerCounts => "the header counts more accounts than are listed"
  | .duplicateAccount => "an address is listed twice"
  | .emptyLookup => "a table look-up that uses no entry"
  | .tooManyAccounts => "more than 256 accounts"
  | .programIndex => "an instruction's program is missing, comes from a table or is the fee payer"
  | .accountIndex => "an instruction names an account that does not exist"
  | .signatureCount => "the number of signatures is not the number of signers"
  | .twoReadings => "these bytes can be read in two ways, as a whole transaction and as a message alone, and the two are not the same"

end TxReader
