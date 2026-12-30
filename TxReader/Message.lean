/-!
# TxReader.Message

What a Solana transaction is made of, how it is written as bytes, and when it is well formed.

A person signs the *message*. A whole transaction is the message and its signatures: they stand before a legacy message or one of
version 0, and after one of version 1. There are three kinds of messages:

* the oldest one ("legacy");
* version 0, which adds look-ups in address tables;
* version 1 ([SIMD-0385](https://github.com/solana-foundation/solana-improvement-documents/blob/eeeeb966deb9169b19a81cb03368b981b8d1cb31/proposals/0385-transaction-v1.md)),
  which is larger, has no tables, and says the priority fee and the limits itself instead of in instructions.
-/

set_option autoImplicit false

namespace TxReader

abbrev Bytes := List UInt8

/-- The most bytes a legacy or version 0 transaction may have, signatures included. -/
def maxSize : Nat := 1232

/-- The most bytes a version 1 transaction may have, signatures included. -/
def maxSizeV1 : Nat := 4096

/-- The three counts at the start of a message. The signers come first in the account list. -/
structure Header where
  /-- How many accounts sign. -/
  signers : UInt8
  /-- How many of the signers are read-only (the last ones). -/
  readOnlySigners : UInt8
  /-- How many of the other accounts are read-only (the last ones). -/
  readOnlyOthers : UInt8
deriving DecidableEq, Repr

/-- One instruction: which program, which accounts (both as positions in the account list), and its data. -/
structure Instruction where
  program : UInt8
  accounts : List UInt8
  data : Bytes
deriving DecidableEq, Repr

/-- One look-up: the address of a table on the chain, and which of its entries the message uses. -/
structure Lookup where
  table : Bytes
  writable : List UInt8
  readOnly : List UInt8
deriving DecidableEq, Repr

/-- The settings of a version 1 message. `none` means that the message does not set it. -/
structure Config where
  /-- In lamports, for the whole transaction. `none` counts as 0. -/
  priorityFee : Option UInt64
  /-- `none` counts as 0. -/
  computeUnitLimit : Option UInt32
  /-- In bytes. `none` counts as 0. -/
  loadedDataLimit : Option UInt32
  /-- Working memory in bytes. `none` counts as 32768. -/
  heapSize : Option UInt32
deriving DecidableEq, Repr

inductive Version where
  | legacy
  | v0
  /-- Only this version has settings. -/
  | v1 (config : Config)
deriving DecidableEq, Repr

/-- The most bytes a transaction of this version may have. -/
def Version.maxSize : Version → Nat
  | .legacy => TxReader.maxSize
  | .v0 => TxReader.maxSize
  | .v1 _ => maxSizeV1

/-- How many bytes the number of signatures takes: one, but version 1 does not write it. -/
def Version.countSize : Version → Nat
  | .legacy => 1
  | .v0 => 1
  | .v1 _ => 0

structure Message where
  version : Version
  header : Header
  /-- The addresses written in the message, 32 bytes each. The first one pays the fee. -/
  keys : List Bytes
  /-- A recent blockhash, or the value of a durable nonce. 32 bytes. -/
  blockhash : Bytes
  instructions : List Instruction
  /-- Empty in a legacy message and in version 1. -/
  lookups : List Lookup
deriving DecidableEq, Repr

structure Transaction where
  /-- 64 bytes each. This library does not check them. -/
  signatures : List Bytes
  message : Message
deriving DecidableEq, Repr

/-! ## Writing -/

/-- Solana's "compact-u16": a length from 0 to 65535 in one, two or three bytes, seven bits per byte, low bits first.
This is the shortest form, [the only one that the network accepts](https://github.com/anza-xyz/solana-sdk/blob/e45c2415bc15076e2db390e0aedf7c5bc764b3a7/short-vec/src/lib.rs#L104-L133). -/
def writeLength (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 16384 then [UInt8.ofNat (n % 128 + 128), UInt8.ofNat (n / 128)]
  else [UInt8.ofNat (n % 128 + 128), UInt8.ofNat (n / 128 % 128 + 128), UInt8.ofNat (n / 16384)]

/-- A list: its length, then its items. -/
def writeList {α : Type} (write : α → Bytes) (l : List α) : Bytes :=
  writeLength l.length ++ l.flatMap write

def writeBytes (b : Bytes) : Bytes := writeLength b.length ++ b

def writeInstruction (ix : Instruction) : Bytes :=
  [ix.program] ++ writeBytes ix.accounts ++ writeBytes ix.data

def writeLookup (l : Lookup) : Bytes :=
  l.table ++ writeBytes l.writable ++ writeBytes l.readOnly

/-- Everything after the version. -/
def writeBody (m : Message) : Bytes :=
  [m.header.signers, m.header.readOnlySigners, m.header.readOnlyOthers]
    ++ writeList id m.keys ++ m.blockhash ++ writeList writeInstruction m.instructions

/-- The number `v` in `n` bytes, lowest byte first. -/
def littleEndian : (n : Nat) → (v : Nat) → Bytes
  | 0, _ => []
  | n + 1, v => UInt8.ofNat (v % 256) :: littleEndian n (v / 256)

/-- The number that such bytes stand for. -/
def ofLittleEndian : Bytes → Nat
  | [] => 0
  | x :: rest => x.toNat + 256 * ofLittleEndian rest

/-- Which settings a version 1 message has, one bit for each four bytes of them: bits 0 and 1 for the priority fee, bit 2 for
the limit of compute units, bit 3 for the limit of loaded data, bit 4 for the working memory. No other bit has a meaning. -/
def Config.mask (c : Config) : Nat :=
  (if c.priorityFee.isSome then 3 else 0) + (if c.computeUnitLimit.isSome then 4 else 0)
    + (if c.loadedDataLimit.isSome then 8 else 0) + (if c.heapSize.isSome then 16 else 0)

def writeOption {α : Type} (write : α → Bytes) : Option α → Bytes
  | none => []
  | some a => write a

/-- The settings that are there, in this order. -/
def writeConfig (c : Config) : Bytes :=
  writeOption (fun v => littleEndian 8 v.toNat) c.priorityFee
    ++ writeOption (fun v => littleEndian 4 v.toNat) c.computeUnitLimit
    ++ writeOption (fun v => littleEndian 4 v.toNat) c.loadedDataLimit
    ++ writeOption (fun v => littleEndian 4 v.toNat) c.heapSize

/-- In version 1 the program and the two lengths of every instruction come first ... -/
def writeInstructionHead (ix : Instruction) : Bytes :=
  [ix.program, UInt8.ofNat ix.accounts.length] ++ littleEndian 2 ix.data.length

/-- ... and then the accounts and the data of every instruction. -/
def writeInstructionTail (ix : Instruction) : Bytes := ix.accounts ++ ix.data

/-- A version 1 message without its first byte. All lengths have a fixed size here. -/
def writeBodyV1 (c : Config) (m : Message) : Bytes :=
  [m.header.signers, m.header.readOnlySigners, m.header.readOnlyOthers]
    ++ littleEndian 4 c.mask ++ m.blockhash
    ++ [UInt8.ofNat m.instructions.length, UInt8.ofNat m.keys.length]
    ++ m.keys.flatMap id ++ writeConfig c
    ++ m.instructions.flatMap writeInstructionHead ++ m.instructions.flatMap writeInstructionTail

/-- The bytes of a message: exactly what gets signed. -/
def serialize (m : Message) : Bytes :=
  match m.version with
  | .legacy => writeBody m
  | .v0 => 128 :: writeBody m ++ writeList writeLookup m.lookups
  | .v1 c => 129 :: writeBodyV1 c m

/-- The bytes of a whole transaction, as it is sent. In version 1 the signatures come last, and without their number: it is
the first number of the header. -/
def serializeTransaction (t : Transaction) : Bytes :=
  match t.message.version with
  | .legacy => writeList id t.signatures ++ serialize t.message
  | .v0 => writeList id t.signatures ++ serialize t.message
  | .v1 _ => serialize t.message ++ t.signatures.flatMap id

/-! ## Well formed -/

/-- How many table entries the message asks to write to. -/
def Message.tableWritable (m : Message) : Nat := (m.lookups.map (·.writable.length)).sum

/-- How many table entries the message only reads. -/
def Message.tableReadOnly (m : Message) : Nat := (m.lookups.map (·.readOnly.length)).sum

/-- Accounts written in the message plus accounts from tables. -/
def Message.accountCount (m : Message) : Nat := m.keys.length + m.tableWritable + m.tableReadOnly

/-- The rules for a message: the network's checks of the bytes
([legacy](https://github.com/anza-xyz/solana-sdk/blob/e45c2415bc15076e2db390e0aedf7c5bc764b3a7/message/src/legacy.rs#L166-L200),
[version 0](https://github.com/anza-xyz/solana-sdk/blob/e45c2415bc15076e2db390e0aedf7c5bc764b3a7/message/src/versions/v0/mod.rs#L124-L204),
[version 1](https://github.com/anza-xyz/solana-sdk/blob/e45c2415bc15076e2db390e0aedf7c5bc764b3a7/message/src/versions/v1/message.rs))
and no address listed twice.

The network [has more limits](https://github.com/anza-xyz/agave/blob/3e2d2a39374b71f33cffdc3f4217edda50b5e43a/runtime-transaction/src/transaction_limits.rs),
which are not here: how many instructions a transaction has, how many accounts it locks, that an address from a table is not
in the list a second time, and in version 1 at most 12 signatures and a working memory of 32 to 256 whole KiB. So a well-formed
message can still be refused by the network. -/
structure WellFormed (m : Message) : Prop where
  /-- Addresses have 32 bytes. -/
  keySizes : ∀ k ∈ m.keys, k.length = 32
  blockhashSize : m.blockhash.length = 32
  tableSizes : ∀ l ∈ m.lookups, l.table.length = 32
  /-- A legacy message has no look-ups. -/
  legacyNoLookups : m.version = .legacy → m.lookups = []
  /-- Neither has one of version 1. -/
  v1NoLookups : ∀ c, m.version = .v1 c → m.lookups = []
  /-- In version 1 the number of instructions, and of the accounts of each, is one byte. -/
  v1Counts : ∀ c, m.version = .v1 c → m.instructions.length < 256 ∧ ∀ ix ∈ m.instructions, ix.accounts.length < 256
  /-- At least one signer is writable: the first account, which pays the fee. -/
  payer : m.header.readOnlySigners.toNat < m.header.signers.toNat
  /-- The counts of the header fit in the account list. -/
  headerFits : m.header.signers.toNat + m.header.readOnlyOthers.toNat ≤ m.keys.length
  /-- No address is listed twice. -/
  noDuplicates : m.keys.Nodup
  /-- Each look-up uses at least one entry. -/
  lookupsUsed : ∀ l ∈ m.lookups, 0 < l.writable.length + l.readOnly.length
  /-- Positions are one byte, so there are at most 256 accounts. -/
  accountLimit : m.accountCount ≤ 256
  /-- A program is written in the message itself (never from a table), and is not the fee payer. -/
  programs : ∀ ix ∈ m.instructions, 0 < ix.program.toNat ∧ ix.program.toNat < m.keys.length
  /-- Every account an instruction names exists. -/
  accountsExist : ∀ ix ∈ m.instructions, ∀ i ∈ ix.accounts, i.toNat < m.accountCount
  /-- The message and its signatures (64 bytes each, and the byte for their number) fit in one transaction: 1232 bytes, or
  4096 in version 1. -/
  size : m.version.countSize + 64 * m.header.signers.toNat + (serialize m).length ≤ m.version.maxSize

/-- The rules for a whole transaction: a well-formed message, and one signature of 64 bytes for each signer. -/
structure WellFormedTransaction (t : Transaction) : Prop where
  message : WellFormed t.message
  signatureSizes : ∀ s ∈ t.signatures, s.length = 64
  signatureCount : t.signatures.length = t.message.header.signers.toNat

end TxReader
