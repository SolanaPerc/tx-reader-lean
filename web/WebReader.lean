import TxReader.Tool

/-!
What the web page calls: `TxReader.answer`, the function of the command line tool, with its answer written as one string.

The first line is the kind of answer, the second one the number of lines that follow, then those lines. `reader.mjs` takes this
apart and checks the count, so a line that is lost or split is an error there and never half an answer.
-/

set_option autoImplicit false

namespace TxReader

def packed (kind : String) (lines : List String) : String :=
  "\n".intercalate (kind :: toString lines.length :: lines)

def Answer.packed : Answer → String
  | .read title true lines => TxReader.packed "understood" (title :: lines)
  | .read title false lines => TxReader.packed "not understood" (title :: lines)
  | .refused why => TxReader.packed "refused" [why.text]
  | .notText => TxReader.packed "not-text" [notTextMessage]
  | .empty => TxReader.packed "empty" ["There is nothing to read."]

@[export tx_reader_web]
def web (messageOnly : Bool) (raw : String) : String := (answer messageOnly .seen raw).packed

end TxReader
