import TxReader.Message

/-!
# TxReader.Say

What a message asks for, one line per instruction.

A line is either *understood*, and then it is one of the actions below, or it is *not understood*, and then it carries
the whole instruction as it is: program, accounts, data. There is no third case and nothing is skipped.

An instruction is understood only if its program, its accounts and its data are exactly those of the action: one more
account or one more byte and it is not understood. If it names an account from a look-up table it is not understood either,
because the message does not say which address that is.

A message of version 1 also has settings. They are shown on lines of their own.
-/

set_option autoImplicit false

namespace TxReader

/-! ## Who is who -/

/-- Where an account comes from. -/
inductive Place where
  /-- The address is written in the message. -/
  | listed (key : Bytes)
  /-- The address is entry `entry` of the table at address `table`. The message does not contain it. -/
  | inTable (table : Bytes) (entry : UInt8)
  /-- A position that points nowhere. Never happens in a message that `parse` accepted (`indexesExist`). -/
  | missing (index : UInt8)
deriving DecidableEq, Repr

structure Account where
  place : Place
  /-- It has to sign. -/
  signs : Bool
  /-- The message asks to change it. The network may still treat it as read-only (a program that is called, a system
  address), never the other way round. -/
  writable : Bool
deriving DecidableEq, Repr

/-- All accounts of a message in the order in which instructions count them: signers that are writable, signers that are
read-only, others that are writable, others that are read-only, then the writable entries of all tables, then the
read-only ones. -/
def accounts (m : Message) : List Account :=
  let s := m.header.signers.toNat
  let w := s - m.header.readOnlySigners.toNat
  let r := m.keys.length - m.header.readOnlyOthers.toNat
  (m.keys.take w).map (fun k => ⟨.listed k, true, true⟩)
    ++ ((m.keys.take s).drop w).map (fun k => ⟨.listed k, true, false⟩)
    ++ ((m.keys.take r).drop s).map (fun k => ⟨.listed k, false, true⟩)
    ++ (m.keys.drop r).map (fun k => ⟨.listed k, false, false⟩)
    ++ m.lookups.flatMap (fun l => l.writable.map fun e => ⟨.inTable l.table e, false, true⟩)
    ++ m.lookups.flatMap (fun l => l.readOnly.map fun e => ⟨.inTable l.table e, false, false⟩)

/-- The account at a position. -/
def pick (all : List Account) (i : UInt8) : Account :=
  all[i.toNat]?.getD ⟨.missing i, false, false⟩

/-- The addresses, if all of them are written in the message. -/
def listedKeys : List Account → Option (List Bytes)
  | [] => some []
  | ⟨.listed k, _, _⟩ :: rest => (listedKeys rest).map (k :: ·)
  | _ :: _ => none

/-! ## The programs -/

/-- `11111111111111111111111111111111` -/
def systemProgram : Bytes := List.replicate 32 0

/-- `ComputeBudget111111111111111111111111111111` -/
def computeBudgetProgram : Bytes :=
  [3, 6, 70, 111, 229, 33, 23, 50, 255, 236, 173, 186, 114, 195, 155, 231,
   188, 140, 229, 187, 197, 247, 18, 107, 44, 67, 155, 58, 64, 0, 0, 0]

/-- `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` -/
def splTokenProgram : Bytes :=
  [6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172,
   28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169]

/-- `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb` -/
def token2022Program : Bytes :=
  [6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218,
   182, 26, 252, 77, 131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252]

/-- `ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL` -/
def associatedTokenProgram : Bytes :=
  [140, 151, 37, 143, 78, 36, 137, 241, 187, 61, 16, 41, 20, 142, 13, 131,
   11, 90, 19, 153, 218, 255, 16, 132, 4, 142, 123, 216, 219, 233, 248, 89]

inductive TokenProgram where
  | splToken
  | token2022
deriving DecidableEq, Repr

def TokenProgram.key : TokenProgram → Bytes
  | .splToken => splTokenProgram
  | .token2022 => token2022Program

/-! ## The actions -/

/-- What `SetAuthority` changes. The other kinds of Token-2022 are not understood. -/
inductive Authority where
  | mint
  | freeze
  | owner
  | close
deriving DecidableEq, Repr

def Authority.code : Authority → UInt8
  | .mint => 0
  | .freeze => 1
  | .owner => 2
  | .close => 3

/-- The three ways to ask for an associated token account. -/
inductive Creation where
  /-- No data: the oldest form. Fails if the account exists. -/
  | noData
  /-- Fails if the account exists. -/
  | create
  /-- Does nothing if the account exists. -/
  | ifMissing
deriving DecidableEq, Repr

def Creation.data : Creation → Bytes
  | .noData => []
  | .create => [0]
  | .ifMissing => [1]

/-- Everything this library understands. Addresses are 32 bytes. -/
inductive Action where
  /-- Send lamports (a billionth of a SOL). -/
  | sendSol (source receiver : Bytes) (lamports : UInt64)
  /-- `Transfer`: the message does not say which token. -/
  | sendToken (program : TokenProgram) (source receiver authority : Bytes) (amount : UInt64)
  /-- `TransferChecked`: the message names the token's mint and its decimals. -/
  | sendTokenChecked (program : TokenProgram) (source mint receiver authority : Bytes) (amount : UInt64) (decimals : UInt8)
  /-- `delegate` may take up to `amount` from `source`. -/
  | approve (program : TokenProgram) (source delegate authority : Bytes) (amount : UInt64)
  /-- Hand over a right over `target`, an account or a mint, or give it up (`none`). To mint and to freeze are then gone for
  ever. The right to close a token account [goes back to its owner](https://github.com/solana-program/token/blob/a33cf713bb4372a7fdfd530deb43d72db6c5b939/program/src/processor.rs#L462-L471). The ownership cannot be given up: both programs refuse it. -/
  | setAuthority (program : TokenProgram) (target current : Bytes) (kind : Authority) (new : Option Bytes)
  /-- Close a token account; its SOL goes to `receiver`. Token-2022 [closes a mint](https://github.com/solana-program/token-2022/blob/23050008d15d60009e59f751df398b20ee801fa8/program/src/processor.rs#L1407-L1425)
  with the same instruction. -/
  | closeAccount (program : TokenProgram) (target receiver authority : Bytes)
  /-- `payer` pays for the token account `account` of `owner` for `mint`. -/
  | createTokenAccount (program : TokenProgram) (how : Creation) (payer account owner mint : Bytes)
  | computeUnitLimit (units : UInt32)
  /-- In millionths of a lamport per unit. -/
  | computeUnitPrice (microLamports : UInt64)
  | heapSize (bytes : UInt32)
  | loadedDataLimit (bytes : UInt32)
deriving DecidableEq, Repr

/-- The program that carries out an action. -/
def Action.program : Action → Bytes
  | .sendSol .. => systemProgram
  | .sendToken p .. => p.key
  | .sendTokenChecked p .. => p.key
  | .approve p .. => p.key
  | .setAuthority p .. => p.key
  | .closeAccount p .. => p.key
  | .createTokenAccount .. => associatedTokenProgram
  | .computeUnitLimit _ => computeBudgetProgram
  | .computeUnitPrice _ => computeBudgetProgram
  | .heapSize _ => computeBudgetProgram
  | .loadedDataLimit _ => computeBudgetProgram

/-- The accounts of an action, in order. -/
def Action.keys : Action → List Bytes
  | .sendSol source receiver _ => [source, receiver]
  | .sendToken _ source receiver authority _ => [source, receiver, authority]
  | .sendTokenChecked _ source mint receiver authority _ _ => [source, mint, receiver, authority]
  | .approve _ source delegate authority _ => [source, delegate, authority]
  | .setAuthority _ target current _ _ => [target, current]
  | .closeAccount _ target receiver authority => [target, receiver, authority]
  | .createTokenAccount p _ payer account owner mint => [payer, account, owner, mint, systemProgram, p.key]
  | .computeUnitLimit _ => []
  | .computeUnitPrice _ => []
  | .heapSize _ => []
  | .loadedDataLimit _ => []

/-- The data of an action. -/
def Action.data : Action → Bytes
  | .sendSol _ _ lamports => [2, 0, 0, 0] ++ littleEndian 8 lamports.toNat
  | .sendToken _ _ _ _ amount => [3] ++ littleEndian 8 amount.toNat
  | .sendTokenChecked _ _ _ _ _ amount decimals => [12] ++ littleEndian 8 amount.toNat ++ [decimals]
  | .approve _ _ _ _ amount => [4] ++ littleEndian 8 amount.toNat
  | .setAuthority _ _ _ kind none => [6, kind.code, 0]
  | .setAuthority _ _ _ kind (some new) => [6, kind.code, 1] ++ new
  | .closeAccount .. => [9]
  | .createTokenAccount _ how _ _ _ _ => how.data
  | .computeUnitLimit units => [2] ++ littleEndian 4 units.toNat
  | .computeUnitPrice price => [3] ++ littleEndian 8 price.toNat
  | .heapSize bytes => [1] ++ littleEndian 4 bytes.toNat
  | .loadedDataLimit bytes => [4] ++ littleEndian 4 bytes.toNat

/-! ## From an instruction to an action -/

def u64At (data : Bytes) (at_ : Nat) : UInt64 := UInt64.ofNat (ofLittleEndian ((data.drop at_).take 8))
def u32At (data : Bytes) (at_ : Nat) : UInt32 := UInt32.ofNat (ofLittleEndian ((data.drop at_).take 4))

def tokenProgram? (key : Bytes) : Option TokenProgram :=
  if key = splTokenProgram then some .splToken
  else if key = token2022Program then some .token2022
  else none

def authority? (code : UInt8) : Option Authority :=
  if code = 0 then some .mint
  else if code = 1 then some .freeze
  else if code = 2 then some .owner
  else if code = 3 then some .close
  else none

def guessToken (p : TokenProgram) (data : Bytes) (keys : List Bytes) : Option Action :=
  match data, keys with
  | 3 :: _, [source, receiver, authority] => some (.sendToken p source receiver authority (u64At data 1))
  | 4 :: _, [source, delegate, authority] => some (.approve p source delegate authority (u64At data 1))
  | 6 :: code :: new, [target, current] =>
    (authority? code).map fun kind =>
      .setAuthority p target current kind (if new = [0] then none else some (new.drop 1))
  | 9 :: _, [target, receiver, authority] => some (.closeAccount p target receiver authority)
  | 12 :: _, [source, mint, receiver, authority] =>
    some (.sendTokenChecked p source mint receiver authority (u64At data 1) (data.getLastD 0))
  | _, _ => none

/-- The only action these bytes could be. `readAction` compares it with the bytes. -/
def guess (program data : Bytes) (keys : List Bytes) : Option Action :=
  if program = systemProgram then
    match keys with
    | [source, receiver] => some (.sendSol source receiver (u64At data 4))
    | _ => none
  else if program = computeBudgetProgram then
    match data with
    | 1 :: _ => some (.heapSize (u32At data 1))
    | 2 :: _ => some (.computeUnitLimit (u32At data 1))
    | 3 :: _ => some (.computeUnitPrice (u64At data 1))
    | 4 :: _ => some (.loadedDataLimit (u32At data 1))
    | _ => none
  else if program = associatedTokenProgram then
    match keys with
    | [payer, account, owner, mint, _, token] =>
      (tokenProgram? token).map fun p =>
        let how := if data = [] then .noData else if data = [0] then .create else .ifMissing
        .createTokenAccount p how payer account owner mint
    | _ => none
  else (tokenProgram? program).bind fun p => guessToken p data keys

/-- Addresses inside the data have 32 bytes as well. -/
def Action.sizes : Action → Bool
  | .setAuthority _ _ _ _ (some new) => new.length = 32
  | _ => true

/-- The action of an instruction. The guess counts only if writing it down again gives exactly this program, these
accounts and this data. -/
def readAction (program data : Bytes) (keys : List Bytes) : Option Action :=
  (guess program data keys).filter fun a =>
    a.program = program ∧ a.keys = keys ∧ a.data = data ∧ a.sizes = true

/-- In version 1 the network [takes the fee and the limits only from the settings](https://github.com/anza-xyz/agave/blob/3e2d2a39374b71f33cffdc3f4217edda50b5e43a/runtime-transaction/src/transaction_meta.rs)
and not from instructions of the compute budget program. Those still run, and use a few compute units, but they set nothing. The
line of such an action says so. -/
def Action.ignored (version : Version) (a : Action) : Bool :=
  match version with
  | .v1 _ => a.program = computeBudgetProgram
  | _ => false

/-! ## The lines -/

/-- Why a line is not understood. -/
inductive Reason where
  /-- This library does not know the program. -/
  | unknownProgram
  /-- It knows the program, but an account comes from a look-up table, so its address is not in the message. -/
  | accountFromTable
  /-- It knows the program, but this instruction, or this form of it, is not one of the actions. -/
  | unknownInstruction
deriving DecidableEq, Repr

inductive Line where
  | understood (action : Action)
  | notUnderstood (why : Reason) (program : Account) (accounts : List Account) (data : Bytes)
deriving DecidableEq, Repr

def Line.isUnderstood : Line → Bool
  | .understood _ => true
  | .notUnderstood .. => false

def knownProgram (p : Place) : Bool :=
  [systemProgram, computeBudgetProgram, splTokenProgram, token2022Program, associatedTokenProgram].any
    fun k => p = .listed k

def reason (program : Account) (named : List Account) : Reason :=
  if knownProgram program.place then
    if (listedKeys named).isSome then .unknownInstruction else .accountFromTable
  else .unknownProgram

/-- The line of one instruction. -/
def sayInstruction (all : List Account) (ix : Instruction) : Line :=
  let program := pick all ix.program
  let named := ix.accounts.map (pick all)
  let action := match program.place, listedKeys named with
    | .listed key, some keys => readAction key ix.data keys
    | _, _ => none
  match action with
  | some a => .understood a
  | none => .notUnderstood (reason program named) program named ix.data

/-! ## The priority fee before version 1 -/

/-- What the instructions of the compute budget program make a legacy or version 0 transaction cost, on top of the fixed fee for each
signature. In version 1 a setting says it. -/
inductive PriorityFee where
  /-- No price is set. -/
  | notSet
  /-- Never more than this. Without a limit of compute units (`limited = false`) the network chooses one, and this is the fee for
  the largest it gives. -/
  | atMost (lamports : Nat) (limited : Bool)
  /-- An instruction of the compute budget program is not understood, and it may set the price. -/
  | notKnown
deriving DecidableEq, Repr

/-- The network [never gives more compute units](https://github.com/anza-xyz/agave/blob/3e2d2a39374b71f33cffdc3f4217edda50b5e43a/runtime-transaction/src/transaction_meta.rs)
than this to a transaction, whatever limit it sets. -/
def mostUnits : Nat := 1400000

def Line.price? : Line → Option Nat
  | .understood (.computeUnitPrice price) => some price.toNat
  | _ => none

def Line.limit? : Line → Option Nat
  | .understood (.computeUnitLimit units) => some units.toNat
  | _ => none

/-- An instruction of the compute budget program that is not understood. The network ignores needless bytes at its end, so it may well
set a price. -/
def Line.hidesFee : Line → Bool
  | .understood _ => false
  | .notUnderstood _ program _ _ => program.place = .listed computeBudgetProgram

def largest (l : List Nat) : Nat := l.foldr max 0

/-- The price times the compute units, in lamports, rounded up as the network does. It refuses a transaction that sets the price
or the limit twice; the largest is taken here. -/
def priorityFee (lines : List Line) : PriorityFee :=
  if lines.any (·.hidesFee) then .notKnown else
  let prices := lines.filterMap (·.price?)
  let limits := lines.filterMap (·.limit?)
  if prices = [] then .notSet else
  let units := if limits = [] then mostUnits else min (largest limits) mostUnits
  .atMost ((largest prices * units + 999999) / 1000000) (limits ≠ [])

/-- What the device shows. -/
structure Screen where
  /-- With the settings of the message, if it is one of version 1. -/
  version : Version
  /-- Whether every instruction was understood. If not, the person must be told. -/
  allUnderstood : Bool
  /-- Who pays the fee. -/
  payer : Option Account
  /-- Everybody who signs, the payer included. -/
  signers : List Account
  /-- One line per instruction, in order. -/
  lines : List Line
deriving Repr

def say (m : Message) : Screen :=
  let all := accounts m
  let lines := m.instructions.map (sayInstruction all)
  { version := m.version
    allUnderstood := lines.all (·.isUnderstood)
    payer := all.head?
    signers := all.filter (·.signs)
    lines := lines }

end TxReader
