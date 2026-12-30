# tx-reader-lean

**Reads a whole Solana transaction before a person signs it, and says in plain lines what it does.** Written in Lean 4, with
proofs that what is read is exactly what gets signed and that no instruction is left out. It is written for small signing
devices; it has not been built for one yet.

```
$ .lake/build/bin/tx-reader < tests/example.txt
Transaction, version 0, 298 bytes
WARNING: this transaction does something that is NOT UNDERSTOOD here
Instructions: 3
Signer: LmHQDLm9kZWsakph1wvavr1ukikBGQaThTPSPyK9Bof (signs, may be changed)
Fee paid by: LmHQDLm9kZWsakph1wvavr1ukikBGQaThTPSPyK9Bof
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

## What is proved

Every claim is a definition in [`TxReader/Statements.lean`](TxReader/Statements.lean), written to be read without the proofs.

* **a. What is written can be read.** Every well-formed message, legacy or version 0, is read back as itself (`ReadsBack`).
* **b. What is read is what gets signed.** If bytes are read as a message, writing that message gives the same bytes. So each
  message has exactly one byte string, and nothing is skipped or left over (`ReadsExactly`, `OneByteString`). The same holds for
  whole transactions with their signatures.
* **c. Every position exists.** Each program and account of an instruction is an address in the message or a named table entry
  (`IndexesExist`). Who signs and what the message asks to change follows from the header by an exact rule, each address in the
  message has one position, and table entries never sign (`RolesListed`, `RolesTables`, `OneRole`, `PayerShown`).
* **d. Nothing is hidden.** There is one line per instruction, in order. The program, accounts and data of an understood
  instruction are exactly those of its line, so there is no byte in it that the line leaves out (`NothingHidden`). A line here is
  a value in Lean, a `Line`; its text is made from it. Amounts and receivers come from exactly their bytes
  (`AmountAndReceiver`), and the actions above are always understood (`ActionsUnderstood`).
  The text starts with the warning exactly if some instruction is not understood (`SummaryHonest`, `TextHonest`). Two different
  addresses never have the same text (`AddressesDiffer`), and the five programs have their known addresses (`ProgramsNamed`).
* **A real transaction, from the bytes to the screen.** For one transaction from mainnet the kernel computes the whole text
  (`RealTransaction`). It is well formed, so the claims above are not about an empty set.

## What is not proved

* **The signatures.** They are read, not checked.
* **The screen**, and the device around the library. The wording of a line and the way numbers are written are tested, not proved
  (but for the one transaction above).
* **The content of look-up tables.** The message names a table and an entry; the address behind it is only on the chain.
* **What programs do.** The layouts of the instructions above are written into `Say.lean` from the programs' own formats and compared
  with a node's reading in the tests. Other programs are not understood. A Token-2022 mint can take a fee from a transfer (the
  line says so) or call another program, and a wallet may show its amounts in another scale. "May be changed" is what the message
  asks for; the network treats some addresses as read-only anyway.
* **That a transaction is a good idea.** "Understood" means that you see what you sign. The total fee is not computed: the lines show
  the limit and the price of compute units, and a high price can cost a lot.
* **That the network will accept it.** The rules for one message are the network's (links in `Message.lean`), but the network also
  refuses more than 64 instructions, more than 255 accounts in one instruction, more accounts than it locks at once, and an
  address from a table that is in the list a second time.

The blockhash, and addresses and table entries that no instruction uses, are read but not shown. Transactions of version 1 are refused.

## Check it

```
bash scripts/check.sh
```

It needs [elan](https://github.com/leanprover/elan) and Node.js with npm. It builds everything, fails if a proof uses an axiom
other than `propext`, `Classical.choice` and `Quot.sound` or if a file has a `sorry`, runs Lean's second check of the proofs, and
runs the tests:

* 44 real transactions from mainnet, legacy and version 0, with up to 6 look-up tables. Every field is the same as in `@solana/web3.js`
  1.98.4, and every line the same as the RPC node's own reading (for the compute budget, web3.js's). 3 real transactions of version 1 are refused.
* 17600 broken variants of them. 6787 are read by both with the same fields and 4384 refused by both. 6429 are read by web3.js and
  refused here, each for a reason that the test finds on its own: web3.js takes needlessly long lengths, bytes left over at the end,
  data shorter than its stated length, positions that do not exist, addresses listed twice and more. No input is read here and
  refused by web3.js.
* 65 transactions made by hand: every action, forms that are almost one, and one with every kind of account.

For all but the broken variants, the whole text is compared, line by line.

The transactions are in `tests/transactions.json`; `tests/record.mjs` recorded them.

**Speed**, compiled, on one core of a desktop computer: about 16 microseconds to read a transaction of 716 bytes (the average of the
44), about 0.4 milliseconds with all its text. The slowest input we made, one instruction that names a thousand table entries, takes 9
milliseconds with its text.
