import TxReader.Message

/-!
# TxReader.Parse

Reading bytes into a message. Every function here is total: it ends on every input, with a message or with the problem.

A *reader* takes bytes and gives back what it read together with the bytes that are left. It never looks past the end:
the only function that takes a byte is `readByte`.
-/

set_option autoImplicit false

namespace TxReader

/-- Why some bytes are refused. -/
inductive Problem where
  /-- More than 1232 bytes, or 4096 in version 1, counting the signatures. -/
  | tooLong
  /-- The bytes end in the middle of something. -/
  | endsEarly
  /-- Bytes are left over after the end. -/
  | leftOver
  /-- A length is not written in its shortest form. -/
  | lengthNotShortest
  /-- A length above 65535. -/
  | lengthTooLarge
  /-- Not legacy, version 0 or version 1. -/
  | unknownVersion
  /-- Version 1: the message has a setting that this library does not know. -/
  | unknownSetting
  /-- Version 1: only one of the two bits for the priority fee. -/
  | halfPriorityFee
  /-- No writable signer, so nobody to pay the fee. -/
  | noPayer
  /-- The header counts more accounts than are listed. -/
  | headerCounts
  /-- An address is listed twice. -/
  | duplicateAccount
  /-- A look-up that uses no entry. -/
  | emptyLookup
  /-- More than 256 accounts. -/
  | tooManyAccounts
  /-- An instruction's program is not in the account list, is the fee payer, or would come from a table. -/
  | programIndex
  /-- An instruction names an account that does not exist. -/
  | accountIndex
  /-- The number of signatures is not the number of signers. -/
  | signatureCount
  /-- The bytes are a whole transaction and also a message, another one. Not said by the readers here but by `answer`. -/
  | twoReadings
deriving DecidableEq, Repr

abbrev Reader (α : Type) := Bytes → Except Problem (α × Bytes)

def readByte : Reader UInt8
  | [] => .error .endsEarly
  | x :: rest => .ok (x, rest)

/-- Read `n` items. Stops at the first one that is not there. -/
def readMany {α : Type} (read : Reader α) : Nat → Reader (List α)
  | 0, b => .ok ([], b)
  | n + 1, b => do
    let (x, b) ← read b
    let (xs, b) ← readMany read n b
    .ok (x :: xs, b)

/-- Read a compact-u16. Only the shortest form is accepted. -/
def readLength : Reader Nat
  | [] => .error .endsEarly
  | x :: b =>
    if x.toNat < 128 then .ok (x.toNat, b) else
    match b with
    | [] => .error .endsEarly
    | y :: b =>
      if y.toNat = 0 then .error .lengthNotShortest else
      if y.toNat < 128 then .ok (x.toNat - 128 + 128 * y.toNat, b) else
      match b with
      | [] => .error .endsEarly
      | z :: b =>
        if z.toNat = 0 then .error .lengthNotShortest else
        if 3 < z.toNat then .error .lengthTooLarge else
        .ok (x.toNat - 128 + 128 * (y.toNat - 128) + 16384 * z.toNat, b)

def readList {α : Type} (read : Reader α) : Reader (List α) := fun b => do
  let (n, b) ← readLength b
  readMany read n b

def readInstruction : Reader Instruction := fun b => do
  let (program, b) ← readByte b
  let (accounts, b) ← readList readByte b
  let (data, b) ← readList readByte b
  .ok (⟨program, accounts, data⟩, b)

def readLookup : Reader Lookup := fun b => do
  let (table, b) ← readMany readByte 32 b
  let (writable, b) ← readList readByte b
  let (readOnly, b) ← readList readByte b
  .ok (⟨table, writable, readOnly⟩, b)

def readHeader : Reader Header := fun b => do
  let (signers, b) ← readByte b
  let (readOnlySigners, b) ← readByte b
  let (readOnlyOthers, b) ← readByte b
  .ok (⟨signers, readOnlySigners, readOnlyOthers⟩, b)

/-- Everything after the version. -/
def readBody (version : Version) : Reader Message := fun b => do
  let (header, b) ← readHeader b
  let (keys, b) ← readList (readMany readByte 32) b
  let (blockhash, b) ← readMany readByte 32 b
  let (instructions, b) ← readList readInstruction b
  match version with
  | .legacy => .ok (⟨version, header, keys, blockhash, instructions, []⟩, b)
  | .v0 => do
    let (lookups, b) ← readList readLookup b
    .ok (⟨version, header, keys, blockhash, instructions, lookups⟩, b)
  | .v1 _ => .error .unknownVersion -- never asked for: `readBodyV1` reads these

/-! ## Version 1 -/

/-- Read a number of `n` bytes, lowest byte first. -/
def readNumber (n : Nat) : Reader Nat := fun b => do
  let (x, b) ← readMany readByte n b
  .ok (ofLittleEndian x, b)

def readU64 : Reader UInt64 := fun b => do
  let (x, b) ← readNumber 8 b
  .ok (UInt64.ofNat x, b)

def readU32 : Reader UInt32 := fun b => do
  let (x, b) ← readNumber 4 b
  .ok (UInt32.ofNat x, b)

/-- Read something only if it is there. -/
def readIf {α : Type} (there : Bool) (read : Reader α) : Reader (Option α) := fun b =>
  if there then do
    let (x, b) ← read b
    .ok (some x, b)
  else .ok (none, b)

/-- Go on only if `c` holds. -/
def need (c : Prop) [Decidable c] (p : Problem) : Except Problem Unit :=
  if c then .ok () else .error p

/-- Read the settings that the mask announces. A bit without a meaning is refused, not skipped. -/
def readConfig (mask : Nat) : Reader Config := fun b => do
  need (mask < 32) .unknownSetting
  need (mask % 4 = 0 ∨ mask % 4 = 3) .halfPriorityFee
  let (priorityFee, b) ← readIf (mask % 4 = 3) readU64 b
  let (computeUnitLimit, b) ← readIf (mask / 4 % 2 = 1) readU32 b
  let (loadedDataLimit, b) ← readIf (mask / 8 % 2 = 1) readU32 b
  let (heapSize, b) ← readIf (mask / 16 % 2 = 1) readU32 b
  .ok (⟨priorityFee, computeUnitLimit, loadedDataLimit, heapSize⟩, b)

/-- The program of an instruction, how many accounts it has, and how many bytes of data. -/
abbrev InstructionHead := UInt8 × Nat × Nat

def readInstructionHead : Reader InstructionHead := fun b => do
  let (program, b) ← readByte b
  let (accounts, b) ← readNumber 1 b
  let (data, b) ← readNumber 2 b
  .ok ((program, accounts, data), b)

/-- The accounts and the data of the instructions with these heads. -/
def readInstructionTails : List InstructionHead → Reader (List Instruction)
  | [], b => .ok ([], b)
  | (program, accounts, data) :: heads, b => do
    let (accounts, b) ← readMany readByte accounts b
    let (data, b) ← readMany readByte data b
    let (more, b) ← readInstructionTails heads b
    .ok (⟨program, accounts, data⟩ :: more, b)

/-- A version 1 message without its first byte. -/
def readBodyV1 : Reader Message := fun b => do
  let (header, b) ← readHeader b
  let (mask, b) ← readNumber 4 b
  let (blockhash, b) ← readMany readByte 32 b
  let (instructionCount, b) ← readNumber 1 b
  let (keyCount, b) ← readNumber 1 b
  let (keys, b) ← readMany (readMany readByte 32) keyCount b
  let (config, b) ← readConfig mask b
  let (heads, b) ← readMany readInstructionHead instructionCount b
  let (instructions, b) ← readInstructionTails heads b
  .ok (⟨.v1 config, header, keys, blockhash, instructions, []⟩, b)

/-! ## All versions -/

/-- The first byte tells the version: below 128 it is already the header of a legacy message, 128 is version 0, 129 is
version 1. -/
def readMessage : Reader Message
  | [] => .error .endsEarly
  | x :: b =>
    if x.toNat < 128 then readBody .legacy (x :: b)
    else if x.toNat = 128 then readBody .v0 b
    else if x.toNat = 129 then readBodyV1 b
    else .error .unknownVersion

/-- The most bytes that something with this first byte may have. -/
def limit (b : Bytes) : Nat := if (b.headD 0).toNat = 129 then maxSizeV1 else maxSize

/-- The rules of `WellFormed` that are not already forced by the reading. -/
def check (m : Message) : Except Problem Unit := do
  let listed := m.keys.length
  let total := m.accountCount
  need (m.header.readOnlySigners.toNat < m.header.signers.toNat) .noPayer
  need (m.header.signers.toNat + m.header.readOnlyOthers.toNat ≤ listed) .headerCounts
  need m.keys.Nodup .duplicateAccount
  need (∀ l ∈ m.lookups, 0 < l.writable.length + l.readOnly.length) .emptyLookup
  need (total ≤ 256) .tooManyAccounts
  need (∀ ix ∈ m.instructions, 0 < ix.program.toNat ∧ ix.program.toNat < listed) .programIndex
  need (m.instructions.all fun ix => ix.accounts.all fun i => i.toNat < total) .accountIndex

/-- **Read a message**, the part of a transaction that is signed. -/
def parse (b : Bytes) : Except Problem Message := do
  need (b.length ≤ limit b) .tooLong
  let (m, rest) ← readMessage b
  need (rest = []) .leftOver
  check m
  need (m.version.countSize + 64 * m.header.signers.toNat + b.length ≤ m.version.maxSize) .tooLong
  .ok m

/-- A transaction of version 1: the message, then one signature for each signer. -/
def parseTransactionV1 (b : Bytes) : Except Problem Transaction := do
  need (b.length ≤ maxSizeV1) .tooLong
  let (m, rest) ← readMessage b
  let (signatures, rest) ← readMany (readMany readByte 64) m.header.signers.toNat rest
  need (rest = []) .leftOver
  check m
  .ok ⟨signatures, m⟩

/-- **Read a whole transaction**. One of version 1 begins with its message, so with the byte 129. Otherwise the signatures come
first, and then a first byte of 128 or more is not a number of signatures that could fit. -/
def parseTransaction (b : Bytes) : Except Problem Transaction :=
  if (b.headD 0).toNat = 129 then parseTransactionV1 b else do
  need ((b.headD 0).toNat < 128) .unknownVersion
  need (b.length ≤ maxSize) .tooLong
  let (signatures, rest) ← readList (readMany readByte 64) b
  need ((rest.headD 0).toNat ≠ 129) .unknownVersion -- a version 1 message has its signatures after it
  let m ← parse rest
  need (signatures.length = m.header.signers.toNat) .signatureCount
  .ok ⟨signatures, m⟩

/-- The same two for a `ByteArray`. -/
def parseBytes (b : ByteArray) : Except Problem Message := parse b.data.toList
def parseTransactionBytes (b : ByteArray) : Except Problem Transaction := parseTransaction b.data.toList

end TxReader
