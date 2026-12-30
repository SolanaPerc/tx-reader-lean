import TxReader

/-!
The command line tool. Hex or base64 in, readable lines out.

    tx-reader TEXT             a whole transaction, with its signatures
    tx-reader --message TEXT   only the message, the part that is signed
    ... --hex | --base64       say which it is, instead of letting the tool see

Without TEXT it reads the text from standard input. Ends with 0 if the bytes were read and every instruction was understood,
3 if they were read but something was not understood, 1 if they were refused, 2 if it was called in a wrong way.

What it says is decided by `TxReader.answer` (`TxReader/Tool.lean`), which the web page calls as well.
-/

open TxReader

def usage : String :=
  "usage: tx-reader [--message] [--hex | --base64] [TEXT]\n" ++
  "Reads a Solana transaction (or with --message only its message), in hex or base64, from TEXT or standard input."

def main (args : List String) : IO UInt32 := do
  let flags := args.filter (·.startsWith "--")
  let texts := args.filter (!·.startsWith "--")
  if flags.any (fun f => f ≠ "--message" ∧ f ≠ "--hex" ∧ f ≠ "--base64") ∨ texts.length > 1
      ∨ (flags.contains "--hex" ∧ flags.contains "--base64") then
    IO.eprintln usage
    return 2
  let raw ← match texts with
    | text :: _ => pure text
    | [] => (← IO.getStdin).readToEnd
  let form : Form := if flags.contains "--hex" then .hex else if flags.contains "--base64" then .base64 else .seen
  let (out, err, status) := (answer (flags.contains "--message") form raw).printed usage
  IO.print out
  IO.eprint err
  return status
