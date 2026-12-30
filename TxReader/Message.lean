/-!
# TxReader.Message

What a Solana transaction is made of, how it is written as bytes, and when it is well formed.

A person signs the *message*. A whole transaction is a list of signatures followed by the message. This library reads two kinds of
messages: the older one ("legacy") and version 0, which adds look-ups in address tables.
Messages of version 1, which the network also has, are refused.
-/

set_option autoImplicit false

namespace TxReader

abbrev Bytes := List UInt8

/-- The most bytes a transaction may have, signatures included. -/
def maxSize : Nat := 1232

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

inductive Version where
  | legacy
  | v0
deriving DecidableEq, Repr

structure Message where
  version : Version
  header : Header
  /-- The addresses written in the message, 32 bytes each. The first one pays the fee. -/
  keys : List Bytes
  /-- A recent blockhash, or the value of a durable nonce. 32 bytes. -/
  blockhash : Bytes
  instructions : List Instruction
  /-- Empty in a legacy message. -/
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

/-- The bytes of a message: exactly what gets signed. -/
def serialize (m : Message) : Bytes :=
  match m.version with
  | .legacy => writeBody m
  | .v0 => 128 :: writeBody m ++ writeList writeLookup m.lookups

/-- The bytes of a whole transaction, as it is sent. -/
def serializeTransaction (t : Transaction) : Bytes :=
  writeList id t.signatures ++ serialize t.message

/-! ## Well formed -/

/-- How many table entries the message asks to write to. -/
def Message.tableWritable (m : Message) : Nat := (m.lookups.map (·.writable.length)).sum

/-- How many table entries the message only reads. -/
def Message.tableReadOnly (m : Message) : Nat := (m.lookups.map (·.readOnly.length)).sum

/-- Accounts written in the message plus accounts from tables. -/
def Message.accountCount (m : Message) : Nat := m.keys.length + m.tableWritable + m.tableReadOnly

/-- The rules for a message: the network's checks of the bytes
([legacy](https://github.com/anza-xyz/solana-sdk/blob/e45c2415bc15076e2db390e0aedf7c5bc764b3a7/message/src/legacy.rs#L166-L200),
[version 0](https://github.com/anza-xyz/solana-sdk/blob/e45c2415bc15076e2db390e0aedf7c5bc764b3a7/message/src/versions/v0/mod.rs#L124-L204))
and no address listed twice.

The network [has more limits](https://github.com/anza-xyz/agave/blob/3e2d2a39374b71f33cffdc3f4217edda50b5e43a/runtime-transaction/src/transaction_limits.rs),
which are not here: how many instructions a transaction has, how many accounts it locks, and that an address from a table is not
in the list a second time. So a well-formed message can still be refused by the network. -/
structure WellFormed (m : Message) : Prop where
  /-- Addresses have 32 bytes. -/
  keySizes : ∀ k ∈ m.keys, k.length = 32
  blockhashSize : m.blockhash.length = 32
  tableSizes : ∀ l ∈ m.lookups, l.table.length = 32
  /-- A legacy message has no look-ups. -/
  legacyNoLookups : m.version = .legacy → m.lookups = []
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
  /-- The message and its signatures (64 bytes each, and one byte for their count) fit in one transaction. -/
  size : 1 + 64 * m.header.signers.toNat + (serialize m).length ≤ maxSize

/-- The rules for a whole transaction: a well-formed message, and one signature of 64 bytes for each signer. -/
structure WellFormedTransaction (t : Transaction) : Prop where
  message : WellFormed t.message
  signatureSizes : ∀ s ∈ t.signatures, s.length = 64
  signatureCount : t.signatures.length = t.message.header.signers.toNat

end TxReader
