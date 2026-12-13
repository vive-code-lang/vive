-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows

namespace Vive.Source.Rows

def topLevel (row : Substring) :=
  !row.isEmpty && !row.front.isWhitespace && row.front != '#' &&
    (row.dropPrefix? "/*".toSubstring).isNone && (row.dropPrefix? "//".toSubstring).isNone

/-- Declarations are read from the lexical view of the file. -/
def endIndented (source : String) (start : Cursor) := (seek source topLevel start).1

/-- The exact source after an indented declaration's header and before
    the next top-level row or EOF. A separating LF belongs to the body. -/
def indented (header : Row) : String × Cursor :=
  let source := header.slice.str
  let start := header.after
  let stop := endIndented source start
  (source.extract ⟨start.byte⟩ ⟨stop.byte⟩,stop)

end Vive.Source.Rows
