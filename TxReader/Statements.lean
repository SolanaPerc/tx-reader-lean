import TxReader.Parse
import TxReader.Say
import TxReader.Text
import TxReader.Tool
import TxReader.Example

/-!
# TxReader.Statements

What is proved, all in one place. Each `def ... : Prop` below is a claim; the proofs are in `TxReader/Proofs/`, under the
same names with a small first letter. To judge the library, read this file and the definitions it uses
(`Message.lean`, `Say.lean`, `Text.lean`, `Tool.lean`, and the readers in `Parse.lean` only if you want to see how they work).
-/

set_option autoImplicit false

namespace TxReader

/-! ## Reading and writing -/

/-- **a. What is written can be read.** Every well-formed message, written as bytes, is read back as itself. -/
def ReadsBack : Prop := ∀ m : Message, WellFormed m → parse (serialize m) = .ok m

/-- **b. What is read is exactly what gets signed.** If some bytes are read as `m`, then `m` is well formed, and writing
`m` gives the same bytes again, every one of them. -/
def ReadsExactly : Prop := ∀ (b : Bytes) (m : Message), parse b = .ok m → WellFormed m ∧ serialize m = b

/-- So no two different byte strings are read as the same message. -/
def OneByteString : Prop := ∀ (b b' : Bytes) (m : Message), parse b = .ok m → parse b' = .ok m → b = b'

/-- `a` for whole transactions. -/
def TransactionReadsBack : Prop :=
  ∀ t : Transaction, WellFormedTransaction t → parseTransaction (serializeTransaction t) = .ok t

/-- `b` for whole transactions. -/
def TransactionReadsExactly : Prop :=
  ∀ (b : Bytes) (t : Transaction), parseTransaction b = .ok t → WellFormedTransaction t ∧ serializeTransaction t = b

/-- No legacy or version 0 transaction above 1232 bytes is read, and none of version 1 above 4096. -/
def SizeLimit : Prop := ∀ (b : Bytes) (t : Transaction), parseTransaction b = .ok t →
  match t.message.version with
  | .legacy => b.length ≤ 1232
  | .v0 => b.length ≤ 1232
  | .v1 _ => b.length ≤ 4096

/-! ## The settings of version 1 -/

/-- **b. The settings are taken from the right bytes.** Bytes 4 to 7 of a version 1 message are the mask, a number with lowest
byte first. It has only the five known bits, and both or none of the two for the priority fee. The values stand after the
addresses, only those with their bit set, in the order fee (8 bytes), compute units, loaded data, working memory (4 bytes
each). -/
def SettingsFromBytes : Prop := ∀ (b : Bytes) (m : Message) (c : Config), parse b = .ok m → m.version = .v1 c →
  let mask := ofLittleEndian ((b.drop 4).take 4)
  let values := b.drop (42 + 32 * m.keys.length)
  let units := if mask % 4 = 3 then 8 else 0
  let loaded := units + if mask / 4 % 2 = 1 then 4 else 0
  let heap := loaded + if mask / 8 % 2 = 1 then 4 else 0
  b.head? = some 129 ∧ mask < 32 ∧ (mask % 4 = 0 ∨ mask % 4 = 3) ∧
  c.priorityFee = (if mask % 4 = 3 then some (u64At values 0) else none) ∧
  c.computeUnitLimit = (if mask / 4 % 2 = 1 then some (u32At values units) else none) ∧
  c.loadedDataLimit = (if mask / 8 % 2 = 1 then some (u32At values loaded) else none) ∧
  c.heapSize = (if mask / 16 % 2 = 1 then some (u32At values heap) else none)

/-- **b. An unknown setting is never skipped.** Bytes that begin like a version 1 message, with a bit in the mask that has no
meaning or with half of a priority fee, are read neither as a message nor as a transaction. -/
def UnknownSettingsRefused : Prop := ∀ b : Bytes, b.head? = some 129 →
  let mask := ofLittleEndian ((b.drop 4).take 4)
  (32 ≤ mask ∨ mask % 4 = 1 ∨ mask % 4 = 2) →
    (∀ m, parse b ≠ .ok m) ∧ ∀ t, parseTransaction b ≠ .ok t

/-! ## Accounts -/

/-- **c. Every position exists.** In a message that was read, each instruction's program is an address in the message, and
not the fee payer's, and each of its accounts is in the account list. -/
def IndexesExist : Prop := ∀ (b : Bytes) (m : Message), parse b = .ok m → ∀ ix ∈ m.instructions,
  (∃ key, 0 < ix.program.toNat ∧ m.keys[ix.program.toNat]? = some key ∧ (pick (accounts m) ix.program).place = .listed key) ∧
  ∀ i ∈ ix.accounts, (accounts m)[i.toNat]? = some (pick (accounts m) i)

/-- **c. Who signs and what is writable, for the addresses in the message.** With `s` signers, `rs` of them read-only, and
`ro` read-only others among `n` addresses: position `i` signs exactly if `i < s`, and is writable exactly if
`i < s - rs` or `s ≤ i < n - ro`. -/
def RolesListed : Prop := ∀ (b : Bytes) (m : Message), parse b = .ok m → ∀ (i : Nat) (key : Bytes), m.keys[i]? = some key →
  let s := m.header.signers.toNat
  let rs := m.header.readOnlySigners.toNat
  let ro := m.header.readOnlyOthers.toNat
  (accounts m)[i]? = some ⟨.listed key, decide (i < s), decide (i < s - rs ∨ (s ≤ i ∧ i < m.keys.length - ro))⟩

/-- **c. The same for table entries.** They come after the addresses. None of them signs. The writable ones come first, and
each is an entry that a look-up of the message names, on the writable or on the read-only side as shown. The last part says
which entry stands where. -/
def RolesTables : Prop := ∀ (b : Bytes) (m : Message), parse b = .ok m →
  (accounts m).length = m.keys.length + m.tableWritable + m.tableReadOnly ∧
  (∀ (i : Nat) (a : Account), m.keys.length ≤ i → (accounts m)[i]? = some a →
    a.signs = false ∧ (a.writable = true ↔ i < m.keys.length + m.tableWritable) ∧
    ∃ l ∈ m.lookups, ∃ entry, a.place = .inTable l.table entry ∧
      entry ∈ (if a.writable then l.writable else l.readOnly)) ∧
  ((accounts m).drop m.keys.length).map (·.place) =
    m.lookups.flatMap (fun l => l.writable.map (Place.inTable l.table)) ++
      m.lookups.flatMap (fun l => l.readOnly.map (Place.inTable l.table))

/-- **c. One address, one role.** An address in the message has one position, so it cannot be shown as read-only in one
place and be writable in another. This is about the addresses in the message: what stands in a table is not known here. -/
def OneRole : Prop := ∀ (b : Bytes) (m : Message), parse b = .ok m → ∀ (i j : Nat) (x y : Account) (key : Bytes),
  (accounts m)[i]? = some x → (accounts m)[j]? = some y → x.place = .listed key → y.place = .listed key → i = j

/-- The screen names a fee payer: the first address, a writable signer. -/
def PayerShown : Prop := ∀ (b : Bytes) (m : Message), parse b = .ok m →
  ∃ key, m.keys.head? = some key ∧ (say m).payer = some ⟨.listed key, true, true⟩

/-- **c. The screen lists everybody who signs**: exactly the first `s` addresses, in order. -/
def SignersShown : Prop := ∀ (b : Bytes) (m : Message), parse b = .ok m →
  (say m).signers.map (·.place) = (m.keys.take m.header.signers.toNat).map .listed

/-! ## The lines -/

/-- What it means that a line tells the whole truth about an instruction.

* Understood: the program, the accounts and the data of the instruction are exactly those of the action, and an address in
  the data has its 32 bytes. The action decides every byte of the instruction, so there is nothing in it that the line
  leaves out.
* Not understood: the line carries the program, all accounts and all data as they are. -/
def Tells (m : Message) (ix : Instruction) : Line → Prop
  | .understood action =>
    m.keys[ix.program.toNat]? = some action.program ∧
    ix.accounts.map (fun i => m.keys[i.toNat]?) = action.keys.map some ∧
    ix.data = action.data ∧
    action.sizes = true
  | .notUnderstood _ program named data =>
    (accounts m)[ix.program.toNat]? = some program ∧
    ix.accounts.map (fun i => (accounts m)[i.toNat]?) = named.map some ∧
    ix.data = data

/-- **d. Nothing is hidden.** There are as many lines as instructions, and line `i` tells the whole truth about
instruction `i`. -/
def NothingHidden : Prop := ∀ (b : Bytes) (m : Message), parse b = .ok m →
  (say m).lines.length = m.instructions.length ∧
  ∀ (i : Nat) (ix : Instruction), m.instructions[i]? = some ix → ∃ line, (say m).lines[i]? = some line ∧ Tells m ix line

/-- Where the amount of an action stands in the data (first byte, number of bytes), and the amount. -/
def Action.amount? : Action → Option (Nat × Nat × Nat)
  | .sendSol _ _ lamports => some (4, 8, lamports.toNat)
  | .sendToken _ _ _ _ amount => some (1, 8, amount.toNat)
  | .sendTokenChecked _ _ _ _ _ amount _ => some (1, 8, amount.toNat)
  | .approve _ _ _ _ amount => some (1, 8, amount.toNat)
  | .computeUnitLimit units => some (1, 4, units.toNat)
  | .computeUnitPrice price => some (1, 8, price.toNat)
  | .heapSize bytes => some (1, 4, bytes.toNat)
  | .loadedDataLimit bytes => some (1, 4, bytes.toNat)
  | _ => none

/-- Which account of the instruction receives something, or may take something, and its address. -/
def Action.receiver? : Action → Option (Nat × Bytes)
  | .sendSol _ receiver _ => some (1, receiver)
  | .sendToken _ _ receiver _ _ => some (1, receiver)
  | .sendTokenChecked _ _ _ receiver _ _ _ => some (2, receiver)
  | .approve _ _ delegate _ _ => some (1, delegate)
  | .closeAccount _ _ receiver _ => some (1, receiver)
  | .createTokenAccount _ _ _ account _ _ => some (1, account)
  | _ => none

/-- **d. Amounts and receivers are taken from the right bytes.** The amount in a line is the number, lowest byte first, that
stands at its place in the data, and the receiver is the address at its position. -/
def AmountAndReceiver : Prop := ∀ (b : Bytes) (m : Message), parse b = .ok m →
  ∀ (i : Nat) (ix : Instruction) (action : Action),
    m.instructions[i]? = some ix → (say m).lines[i]? = some (.understood action) →
    (∀ start width amount, action.amount? = some (start, width, amount) →
      start + width ≤ ix.data.length ∧ amount = ofLittleEndian ((ix.data.drop start).take width)) ∧
    (∀ position key, action.receiver? = some (position, key) →
      ∃ index, ix.accounts[position]? = some index ∧ m.keys[index.toNat]? = some key)

/-- **d. These actions are always understood.** If an instruction is exactly an action of the list, its line says so. -/
def ActionsUnderstood : Prop := ∀ (b : Bytes) (m : Message), parse b = .ok m →
  ∀ (i : Nat) (ix : Instruction) (action : Action), m.instructions[i]? = some ix →
    Tells m ix (.understood action) → (say m).lines[i]? = some (.understood action)

/-- **d. The summary is honest.** The screen says "all understood" exactly if no line is a "not understood" line. -/
def SummaryHonest : Prop := ∀ m : Message,
  (say m).allUnderstood = false ↔
    ∃ (i : Nat) (why : Reason) (program : Account) (named : List Account) (data : Bytes),
      (say m).lines[i]? = some (.notUnderstood why program named data)

/-- **d. The same in the text.** The text starts with the warning exactly if some line is not understood, and otherwise
with the sentence that everything was understood. The text of every line is in it. -/
def TextHonest : Prop := ∀ m : Message,
  ((say m).text.head? = some (if (say m).allUnderstood then allClear else warning)) ∧ allClear ≠ warning ∧
  ∀ (i : Nat) (line : Line), (say m).lines[i]? = some line → ∃ before after, (say m).text = before ++ numbered m.version i line ++ after

/-- **d. The whole text**, and there is nothing else in it: whether everything was understood, the number of instructions, the
signers, the fee payer, the priority fee, in version 1 with one line for each of the other three settings (also for one that is not
set), and the text of each line in order. -/
def WholeText : Prop := ∀ m : Message, (say m).text =
  [if (say m).allUnderstood then allClear else warning, s!"Instructions: {(say m).lines.length}"]
    ++ (say m).signers.map (fun a => "Signer: " ++ a.text)
    ++ (say m).payer.toList.map (fun a => "Fee paid by: " ++ a.place.text)
    ++ (match m.version with
        | .legacy => [(priorityFee (say m).lines).text]
        | .v0 => [(priorityFee (say m).lines).text]
        | .v1 c => [priorityFeeText c.priorityFee, computeUnitText c.computeUnitLimit, loadedDataText c.loadedDataLimit,
            heapSizeText c.heapSize])
    ++ ((say m).lines.mapIdx (numbered m.version)).flatten

/-- **d. The priority fee is not more than shown** (legacy and version 0).

* It is "not known" exactly if some instruction of the compute budget program is not understood.
* If it is "not set", no line sets a price.
* If it is "at most `n` lamports", then for every price in the lines, and for every number of compute units that the network can take
  from it (`mostUnits` or less, and not more than the limit if one is set), the price times the units is at most `n` lamports; a
  price is in millionths of a lamport. -/
def FeeBound : Prop := ∀ m : Message,
  let lines := (say m).lines
  (priorityFee lines = .notKnown ↔ ∃ why program named data,
    Line.notUnderstood why program named data ∈ lines ∧ program.place = .listed computeBudgetProgram) ∧
  (priorityFee lines = .notSet → ∀ price, Line.understood (.computeUnitPrice price) ∉ lines) ∧
  ∀ n limited, priorityFee lines = .atMost n limited →
    (limited = true ↔ ∃ limit, Line.understood (.computeUnitLimit limit) ∈ lines) ∧
    ∀ price units, Line.understood (.computeUnitPrice price) ∈ lines → units ≤ mostUnits →
      (limited = true → ∃ limit, Line.understood (.computeUnitLimit limit) ∈ lines ∧ units ≤ limit.toNat) →
      price.toNat * units ≤ n * 1000000

/-- **d. An action that sets nothing is marked.** The text of an understood action is its number and its own text. Exactly for an
action of the compute budget program in a version 1 message, `ignoredText` follows. (An instruction of that program that is not
one of the actions is not understood, as in the other versions.) -/
def IgnoredMarked : Prop := ∀ (m : Message) (i : Nat) (a : Action), (say m).lines[i]? = some (.understood a) →
  numbered m.version i (.understood a) = [s!"{i + 1}. {a.text ++ if a.ignored m.version then ignoredText else ""}"] ∧
  (a.ignored m.version = true ↔ (∃ c, m.version = .v1 c) ∧ a.program = computeBudgetProgram)

/-- Two different addresses never have the same text. -/
def AddressesDiffer : Prop := ∀ key key' : Bytes, key.length = 32 → key'.length = 32 → address key = address key' → key = key'

/-- The bytes of the five programs are the addresses that people know. -/
def ProgramsNamed : Prop :=
  address systemProgram = "11111111111111111111111111111111" ∧
  address computeBudgetProgram = "ComputeBudget111111111111111111111111111111" ∧
  address splTokenProgram = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA" ∧
  address token2022Program = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb" ∧
  address associatedTokenProgram = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"

/-! ## What the tool and the web page answer -/

/-- **e. An answer has one reading.** `answer` is what the command line tool prints and what the web page shows. If it shows a whole
transaction, then the bytes in the text are that transaction, the lines are its text, and the same bytes are not a message as well: a
message that also looks like a harmless transaction is never shown as that. If it was asked for a message alone, the bytes are that
message. -/
def OneReading : Prop := ∀ (form : Form) (raw title : String) (understood : Bool) (lines : List String),
  (answer false form raw = .read title understood lines → ∃ text b t,
    stripped raw = some text ∧ decode form text = some b ∧ parseTransaction b = .ok t ∧ (∀ m, parse b ≠ .ok m) ∧
    understood = (say t.message).allUnderstood ∧ lines = (say t.message).text) ∧
  (answer true form raw = .read title understood lines → ∃ text b m,
    stripped raw = some text ∧ decode form text = some b ∧ parse b = .ok m ∧
    understood = (say m).allUnderstood ∧ lines = (say m).text)

/-! ## A real transaction -/

/-- **From the bytes to the screen.** A transaction from mainnet (`Example.lean`) is read, so it is well formed, and this is its
whole text. The claims above are therefore not about an empty set. -/
def RealTransaction : Prop := ∃ t : Transaction, parseTransaction realBytes = .ok t ∧ WellFormedTransaction t ∧
  (say t.message).text = [
    "Every instruction was understood",
    "Instructions: 3",
    "Signer: 2snHEaUoikJ4Lm9FMt3KJdPcDsqw2adezPjsaqT1Mq9N (signs, may be changed)",
    "Fee paid by: 2snHEaUoikJ4Lm9FMt3KJdPcDsqw2adezPjsaqT1Mq9N",
    "Priority fee: not set, so 0",
    "1. Send 0.005 SOL (5000000 lamports) from 2snHEaUoikJ4Lm9FMt3KJdPcDsqw2adezPjsaqT1Mq9N to 9CZMaN9hUZR2j8kw5WcTrzgezu1XNXUZSCy4UfZJRbe6",
    "2. Create token account GHH1AHwzsJmB2Av8iMU61va4pF75LkW5PsPvjUHTevoD of 9CZMaN9hUZR2j8kw5WcTrzgezu1XNXUZSCy4UfZJRbe6 for token A7bdiYdS5GjqGFtxf17ppRHtDKPkkRqbKtR27dxvQXaS if it does not exist, paid by 2snHEaUoikJ4Lm9FMt3KJdPcDsqw2adezPjsaqT1Mq9N (SPL Token)",
    "3. Send 0.00006871 of token A7bdiYdS5GjqGFtxf17ppRHtDKPkkRqbKtR27dxvQXaS (6871 units, 8 decimals) from token account 5N5mNV2TUaZcsxkQp6vLnwgUayL7dSxwSKjN8SXxWM1U to token account GHH1AHwzsJmB2Av8iMU61va4pF75LkW5PsPvjUHTevoD, by authority of 2snHEaUoikJ4Lm9FMt3KJdPcDsqw2adezPjsaqT1Mq9N (SPL Token)"]

/-- **The same for version 1**, with its settings. -/
def RealTransactionV1 : Prop := ∃ t : Transaction, parseTransaction realBytesV1 = .ok t ∧ WellFormedTransaction t ∧
  (∃ c, t.message.version = .v1 c) ∧ (say t.message).text = [
    "Every instruction was understood",
    "Instructions: 1",
    "Signer: 2UADLZxxVz8Efte2dR4zWkR4v2dDBwPUrwxEX8ddKiHb (signs, may be changed)",
    "Fee paid by: 2UADLZxxVz8Efte2dR4zWkR4v2dDBwPUrwxEX8ddKiHb",
    "Priority fee: 0.000002 SOL (2000 lamports) for the whole transaction",
    "Limit of compute units: 12000",
    "Limit of loaded account data: 8388608 bytes",
    "Working memory: not set, so 32768 bytes",
    "1. Close token account or mint EanesC5iggCWXoQfCkxd8E1jRqpPnjM2EFyryjBs4phM and send its SOL to 2UADLZxxVz8Efte2dR4zWkR4v2dDBwPUrwxEX8ddKiHb, by authority of 2UADLZxxVz8Efte2dR4zWkR4v2dDBwPUrwxEX8ddKiHb (Token-2022)"]

end TxReader
