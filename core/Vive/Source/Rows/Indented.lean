-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows
import Vive.Surface.Lexer.Lines

namespace Vive.Source.Rows

def topLevel (row : Substring) :=
  !row.trim.isEmpty && !row.front.isWhitespace && row.front != '#' &&
    (row.dropPrefix? "/*".toSubstring).isNone && (row.dropPrefix? "//".toSubstring).isNone

def indentStep (row : Row) (pending : Nat) : Option Nat :=
  if pending > 0 then some (pending-1)
  else if topLevel row.slice then none
  else some (Surface.Lexer.continued row.slice)

def endIndented (source : String) (start : Cursor) := (seekBy source indentStep start 0).1

/-- The exact source after an indented declaration's header and before
    the next top-level row or EOF. A separating LF belongs to the body. -/
def indented (header : Row) : String × Cursor :=
  let source := header.slice.str
  let start := header.after
  let stop := endIndented source start
  (source.extract ⟨start.byte⟩ ⟨stop.byte⟩,stop)

end Vive.Source.Rows
