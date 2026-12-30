# tx-reader-lean

**Reads a whole Solana transaction before a person signs it, and says in plain lines what it does.** Written in Lean 4, with
proofs that what is read is exactly what gets signed and that no instruction is left out. It is written for small signing
devices; it has not been built for one yet.

It reads legacy transactions, version 0 and version 1 ([SIMD-0385](https://github.com/solana-foundation/solana-improvement-documents/blob/eeeeb966deb9169b19a81cb03368b981b8d1cb31/proposals/0385-transaction-v1.md)).

```
$ .lake/build/bin/tx-reader < tests/example.txt
Transaction, version 0, 298 bytes
WARNING: this transaction does something that is NOT UNDERSTOOD here
Instructions: 3
Signer: LmHQDLm9kZWsakph1wvavr1ukikBGQaThTPSPyK9Bof (signs, may be changed)
Fee paid by: LmHQDLm9kZWsakph1wvavr1ukikBGQaThTPSPyK9Bof
Priority fee: not set, so 0
1. Set the limit of compute units to 30000
2. Send 1.5 SOL (1500000000 lamports) from LmHQDLm9kZWsakph1wvavr1ukikBGQaThTPSPyK9Bof to 3qmDhMa92nYu2w1bq51vMKQEwdW7FKo9JjWEEbsyJVYa
3. NOT UNDERSTOOD (unknown program): program MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr, accounts: 1, bytes of data: 5
     account LmHQDLm9kZWsakph1wvavr1ukikBGQaThTPSPyK9Bof (signs, may be changed)
     data 68656c6c6f
```

The tool takes hex or base64, as an argument or on standard input; `--message` reads only the message, the part that is signed.
In Lean: `parse`, `parseTransaction`, `serialize`, `say`. All of them end on every input, and the only dependency is Lean.

**It understands** SOL transfers; Transfer, TransferChecked, Approve, SetAuthority (mint, freeze, owner, close) and CloseAccount of
SPL Token and Token-2022; the compute budget; the creation of associated token accounts. Everything else gets a "NOT UNDERSTOOD"
line with the program, all accounts and all data. So does an instruction with an account from a look-up table, because the message
does not contain that address, and one with even one byte or one account more than its usual form.

**The priority fee is shown in SOL**, also for legacy and version 0, where the instructions only set a price and a limit:

```
Priority fee: at most 0.000176175 SOL (176175 lamports), the price times the compute units that it may use
```

**Bytes that can be read in two ways are refused.** A message can be built so that its own bytes are also a whole transaction with
another, harmless message inside. A wallet would sign the one, and a reader would show the other. The tool answers only if one reading
is possible, or if `--message` says which one is meant.

**A message of version 1 also has settings**: the priority fee, the limits of compute units and of loaded data, and the working
memory. Each has its own line, also when it is not set. A setting that the library does not know is refused, not skipped. In
version 1 instructions of the compute budget program set nothing, so the line of such an action ends with "SETS NOTHING".

```
Priority fee: 0.000002 SOL (2000 lamports) for the whole transaction
Limit of compute units: 12000
Limit of loaded account data: 8388608 bytes
Working memory: not set, so 32768 bytes
```

## What is proved

Every claim is a definition in [`TxReader/Statements.lean`](TxReader/Statements.lean), written to be read without the proofs.

* **a. What is written can be read.** Every well-formed message, of all three versions, is read back as itself (`ReadsBack`).
* **b. What is read is what gets signed.** If bytes are read as a message, writing that message gives the same bytes. So each
  message has exactly one byte string, and nothing is skipped or left over (`ReadsExactly`, `OneByteString`). The same holds for
  whole transactions with their signatures. The settings of version 1 come from exactly their bytes, and a message with an
  unknown one is not read (`SettingsFromBytes`, `UnknownSettingsRefused`). The largest size is 1232 bytes, and 4096 in version 1
  (`SizeLimit`).
* **c. Every position exists.** Each program and account of an instruction is an address in the message or a named table entry
  (`IndexesExist`). Who signs and what the message asks to change follows from the header by an exact rule, each address in the
  message has one position, and table entries never sign (`RolesListed`, `RolesTables`, `OneRole`, `PayerShown`).
* **d. Nothing is hidden.** There is one line per instruction, in order. The program, accounts and data of an understood
  instruction are exactly those of its line, so there is no byte in it that the line leaves out (`NothingHidden`). A line here is
  a value in Lean, a `Line`; its text is made from it. Amounts and receivers come from exactly their bytes
  (`AmountAndReceiver`), and the actions above are always understood (`ActionsUnderstood`).
  The text starts with the warning exactly if some instruction is not understood (`SummaryHonest`, `TextHonest`). Two different
  addresses never have the same text (`AddressesDiffer`), and the five programs have their known addresses (`ProgramsNamed`).
  `WholeText` says what the text consists of, with all four settings of version 1, and `SignersShown` that every signer is in it.
  Compute budget actions in version 1 are marked as setting nothing (`IgnoredMarked`). Before version 1 the price times the compute
  units is never more than the priority fee in the text, and the fee is "not known" exactly if an instruction of the compute budget
  program is not understood (`FeeBound`).
* **e. An answer has one reading.** If the tool shows a whole transaction, the same bytes are not also a message (`OneReading`).
* **Real transactions, from the bytes to the screen.** For one transaction of version 0 and one of version 1 from mainnet the
  kernel computes the whole text (`RealTransaction`, `RealTransactionV1`). They are well formed, so the claims above are not
  about an empty set.

## What is not proved

* **The signatures.** They are read, not checked.
* **The screen**, and the device around the library. The wording of a line and the way numbers are written are tested, not proved
  (but for the two transactions above).
* **The content of look-up tables.** The message names a table and an entry; the address behind it is only on the chain.
* **What programs do.** The layouts of the instructions above are written into `Say.lean` from the programs' own formats and compared
  with a node's reading in the tests. Other programs are not understood. A Token-2022 mint can take a fee from a transfer (the
  line says so) or call another program, and a wallet may show its amounts in another scale. "May be changed" is what the message
  asks for; the network treats some addresses as read-only anyway.
* **That a transaction is a good idea.** "Understood" means that you see what you sign. The priority fee can be large:
  look at its line. The fixed fee for each signature is not shown.
* **That the network will accept it.** The rules for one message are the network's (links in `Message.lean`), but the network also
  refuses more than 64 instructions, more than 255 accounts in one instruction, more accounts than it locks at once, and an
  address from a table that is in the list a second time. In version 1 it also refuses more than 12 signatures and a working
  memory that is not 32 to 256 whole KiB.
* **What the network does with the settings.** That a limit which is not set counts as 0, and that the compute budget program
  sets nothing in version 1, is written into the library from [the network's code](https://github.com/anza-xyz/agave/blob/3e2d2a39374b71f33cffdc3f4217edda50b5e43a/runtime-transaction/src/transaction_meta.rs).
  A limit above the network's own largest one counts as that one; the line shows what the message asks for. That largest one, 1400000
  compute units, and the way the priority fee is computed from price and limit are from the same code.

The blockhash, and addresses and table entries that no instruction uses, are read but not shown. A version after 1 is refused.

## In a web page

[`web/`](web/README.md) compiles this library to WebAssembly, so that a page can read a pasted transaction in the browser. It is the
same Lean code as the command line tool: both call `answer` in [`TxReader/Tool.lean`](TxReader/Tool.lean). The proofs are about the Lean
code; the compiler, the runtime, the WebAssembly build, the browser and the page are not proved. `bash web/build.sh` builds it, and
`node web/check.mjs` compares it with the native code on all inputs of the tests.

## Check it

```
bash scripts/check.sh
```

It needs [elan](https://github.com/leanprover/elan) and Node.js with npm. It builds everything, fails if a proof uses an axiom
other than `propext`, `Classical.choice` and `Quot.sound` or if a file has a `sorry`, runs Lean's second check of the proofs, and
runs the tests:

* 108 real transactions from mainnet: 44 legacy and version 0, with up to 6 look-up tables, and 64 of version 1, up to 4016 bytes.
  Every field is the same as in `@solana/web3.js` 1.98.4, or for version 1 in [Kit](https://github.com/anza-xyz/kit) 8.7.0 (who signs
  and what may be changed: web3.js's rule for the same header). Every understood line, and every setting of version 1, is the same
  as the RPC node's own reading (for the compute budget, web3.js's).
* 17600 broken variants of the 44. 6787 are read by both with the same fields and 4443 refused by both. 6370 are read by web3.js and
  refused here, each for a reason that the test finds on its own: web3.js takes needlessly long lengths, bytes left over at the end,
  data shorter than its stated length, positions that do not exist, addresses listed twice and more. No input is read here and
  refused by web3.js.
* 19200 broken variants of the 64. 6670 are read by both with the same fields and 6565 refused by both. 5965 are read by Kit and
  refused here, again each for a reason that the test finds: Kit takes unknown settings, bytes left over, positions that do not
  exist, more than 4096 bytes and more. No input is read here and refused by Kit. (Each variant goes to the
  library for the version that it begins like: 59 of the 17600 to Kit, 980 of these to web3.js.)
* 105 transactions made by hand: every action, forms that are almost one, one with every kind of account, priority fees of all kinds,
  and version 1 with each set of settings.
* 40 messages whose bytes are also a whole transaction: all refused, and with `--message` read as what is signed.

For all but the broken variants, the whole text is compared, line by line.

The transactions are in `tests/transactions.json`; `tests/record.mjs` and `tests/record-v1.mjs` recorded them.

With Rust, `bash scripts/check-network.sh` gives all these inputs, 37053, to the network's own two readers as well: the one of the
validator, `agave-transaction-view`, and the one of `solana-sdk`. Everything that is read here is read by both, and with the same
fields by `solana-sdk` (without look-ups and roles). Everything that is refused here is refused by both, except an address listed
twice and a transaction that is too long, which the network checks in a later step.

**Speed**, compiled, on one core of a desktop computer: about 16 microseconds to read a transaction of 716 bytes (the average of the
44), about 0.4 milliseconds with all its text. For version 1 it is about 40 microseconds and half a millisecond, for 1514 bytes. The
slowest input we made, 4096 bytes of version 1 that name about 3900 accounts, takes 31 milliseconds with its text.
