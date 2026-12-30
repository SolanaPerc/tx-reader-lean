import TxReader

/-!
For the tests. Reads one transaction in hex per line, each line with its line end, and answers with one line each:

* `--fields`: `refused PROBLEM`, or every field that was read, in a fixed order, to be compared with another reader;
* `--text`: `refused PROBLEM`, or the lines of the screen, separated by tabs;
* `--tool`: what the command line tool prints and how it ends. Here a line is `t` or, for a message alone, `m`, and then the text;
* `--speed`: reads all of them many times and prints how long one takes.
-/

open TxReader

def flag (b : Bool) : String := if b then "1" else "0"

def fields (t : Transaction) : String :=
  let m := t.message
  let list (l : List String) := ",".intercalate l
  " ".intercalate [
    match m.version with
      | .legacy => "legacy"
      | .v0 => "v0"
      | .v1 c =>
        let value (v : Option Nat) := (v.map toString).getD "-"
        s!"v1:{value (c.priorityFee.map (·.toNat))},{value (c.computeUnitLimit.map (·.toNat))},{value (c.loadedDataLimit.map (·.toNat))},{value (c.heapSize.map (·.toNat))}",
    list (t.signatures.map hex),
    s!"{m.header.signers},{m.header.readOnlySigners},{m.header.readOnlyOthers}",
    list (m.keys.map hex),
    hex m.blockhash,
    list (m.instructions.map fun ix => s!"{ix.program}:{hex ix.accounts}:{hex ix.data}"),
    list (m.lookups.map fun l => s!"{hex l.table}:{hex l.writable}:{hex l.readOnly}"),
    list ((accounts m).map fun a => flag a.signs ++ flag a.writable)]

def answerWith (render : Transaction → String) (line : String) : String :=
  match fromHex line.toList with
  | none => "not hex"
  | some b => match parseTransaction b with
    | .ok t => render t
    | .error p => "refused " ++ ((reprStr p).splitOn ".").getLastD ""

@[noinline] def parseOnce (b : Bytes) : IO Nat :=
  pure (match parseTransaction b with | .ok t => t.message.keys.length | .error _ => 0)

@[noinline] def sayOnce (b : Bytes) : IO Nat :=
  pure (match parseTransaction b with | .ok t => (say t.message).text.length | .error _ => 0)

def time (name : String) (work : Bytes → IO Nat) (inputs : Array Bytes) (rounds : Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut sum := 0
  for _ in [0:rounds] do
    for b in inputs do sum := sum + (← work b)
  let stop ← IO.monoNanosNow
  let bytes := inputs.foldl (fun n b => n + b.length) 0
  IO.println s!"{name}: {(stop - start) / (rounds * inputs.size * 1000)} microseconds for one transaction of {bytes / inputs.size} bytes on average ({rounds * inputs.size} runs, {sum} things counted)"

def main (args : List String) : IO UInt32 := do
  let input ← IO.getStdin
  let lines := (← input.readToEnd).splitOn "\n" |>.dropLast
  match args with
  | ["--fields"] => for l in lines do IO.println (answerWith fields l)
  | ["--text"] => for l in lines do IO.println (answerWith (fun t => "\t".intercalate (say t.message).text) l)
  | ["--tool"] =>
    for l in lines do
      let (out, err, status) := (answer (l.startsWith "m") .seen (String.ofList (l.toList.drop 1))).printed "usage"
      IO.print s!"{out}{err}status {status}\n"
  | ["--speed"] =>
    let inputs := (lines.filterMap fun l => fromHex l.toList).toArray
    time "parse" parseOnce inputs 200
    time "parse, say and text" sayOnce inputs 50
  | _ => IO.eprintln "usage: --fields | --text | --tool | --speed"; return 2
  return 0
