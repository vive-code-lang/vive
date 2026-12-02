-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Surface

inductive ViewKind where
  | bytes | mutableBytes | words
  deriving DecidableEq, Hashable, Inhabited, Repr

/-- Numeric domains, records, sums and resources all refer to a declaration by its
    resolved name. Their representation belongs to the declaring environment. -/
inductive Ty where
  | named (name : String)
  | result (ok err : Ty)
  | host (name : String)
  | hostSlice (element : Ty) | text | rawWord
  | view (kind : ViewKind)
  deriving DecidableEq, Hashable, Inhabited, Repr

def Ty.spelling : Ty → String
  | .named n => n | .host n => "host " ++ n
  | .hostSlice elem => "slice " ++ elem.spelling | .text => "str" | .rawWord => "word"
  | .view .words => "Words" | .view _ => "Bytes"
  | .result ok err => "Result[" ++ ok.spelling ++ "," ++ err.spelling ++ "]"

instance : ToString Ty := ⟨Ty.spelling⟩

end Vive.Surface
