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
  /-- More than 1232 bytes, counting the signatures. -/
  | tooLong
  /-- The bytes end in the middle of something. -/
  | endsEarly
  /-- Bytes are left over after the end. -/
  | leftOver
  /-- A length is not written in its shortest form. -/
  | lengthNotShortest
  /-- A length above 65535. -/
  | lengthTooLarge
  /-- Not legacy and not version 0. -/
  | unknownVersion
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

/-- The first byte tells the version: below 128 it is already the header of a legacy message, 128 is version 0. -/
def readMessage : Reader Message
  | [] => .error .endsEarly
  | x :: b =>
    if x.toNat < 128 then readBody .legacy (x :: b)
    else if x.toNat = 128 then readBody .v0 b
    else .error .unknownVersion

/-- Go on only if `c` holds. -/
def need (c : Prop) [Decidable c] (p : Problem) : Except Problem Unit :=
  if c then .ok () else .error p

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
  need (b.length ≤ maxSize) .tooLong
  let (m, rest) ← readMessage b
  need (rest = []) .leftOver
  check m
  need (1 + 64 * m.header.signers.toNat + b.length ≤ maxSize) .tooLong
  .ok m

/-- **Read a whole transaction**: the signatures, then the message. A first byte of 128 or more is not a number of signatures
that could fit: transactions of version 1 begin like that. -/
def parseTransaction (b : Bytes) : Except Problem Transaction := do
  need ((b.headD 0).toNat < 128) .unknownVersion
  need (b.length ≤ maxSize) .tooLong
  let (signatures, rest) ← readList (readMany readByte 64) b
  let m ← parse rest
  need (signatures.length = m.header.signers.toNat) .signatureCount
  .ok ⟨signatures, m⟩

/-- The same two for a `ByteArray`. -/
def parseBytes (b : ByteArray) : Except Problem Message := parse b.data.toList
def parseTransactionBytes (b : ByteArray) : Except Problem Transaction := parseTransaction b.data.toList

end TxReader
