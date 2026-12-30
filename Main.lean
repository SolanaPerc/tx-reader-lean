import TxReader

/-!
The command line tool. Hex or base64 in, readable lines out.

    tx-reader TEXT             a whole transaction, with its signatures
    tx-reader --message TEXT   only the message, the part that is signed
    ... --hex | --base64       say which it is, instead of letting the tool see

Without TEXT it reads the text from standard input. Ends with 0 if the bytes were read and every instruction was understood,
3 if they were read but something was not understood, 1 if they were refused, 2 if it was called in a wrong way.
-/

open TxReader

def usage : String :=
  "usage: tx-reader [--message] [--hex | --base64] [TEXT]\n" ++
  "Reads a Solana transaction (or with --message only its message), in hex or base64, from TEXT or standard input."

def show_ (what : String) (size : Nat) (m : Message) : IO UInt32 := do
  let kind := match m.version with | .legacy => "legacy" | .v0 => "version 0" | .v1 _ => "version 1"
  IO.println s!"{what}, {kind}, {size} bytes"
  let screen := say m
  for line in screen.text do IO.println line
  return if screen.allUnderstood then 0 else 3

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
  let text := String.ofList (raw.toList.filter (!·.isWhitespace))
  -- Two digits for a byte: anything longer cannot be a transaction, and is not even decoded.
  if text.length > 2 * maxSizeV1 then
    IO.println s!"REFUSED: {Problem.tooLong.text}"
    return 1
  let bytes? :=
    if flags.contains "--hex" then fromHex text.toList
    else if flags.contains "--base64" then fromBase64 text.toList
    else fromText text
  match bytes? with
  | none =>
    IO.eprintln "This is neither hex nor base64."
    return 2
  | some [] =>
    IO.eprintln usage
    return 2
  | some b =>
    if flags.contains "--message" then
      match parse b with
      | .ok m => show_ "Message" b.length m
      | .error p => do IO.println s!"REFUSED: {p.text}"; return 1
    else
      match parseTransaction b with
      | .ok t => show_ "Transaction" b.length t.message
      | .error p => do IO.println s!"REFUSED: {p.text}"; return 1
