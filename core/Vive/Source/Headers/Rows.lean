-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Comments
import Vive.Source.Syntax

namespace Vive.Source.Headers
open Rows (Row Cursor)

/-- Collect a code group's nonempty rows through the first unindented end. -/
def codeBody (text : String) (c : Cursor) (d : Declaration) : Except String (Cursor × Declaration) := do
  if _h : c.byte < text.utf8ByteSize then
    let r := c.row text
    if codeEnd r.slice then return (r.after,d)
    let ws := lineTokens r.slice
    let d := if ws.isEmpty then d else {d with body := d.body.push ⟨r.number,.text ws,d.header.file,1⟩}
    codeBody text r.after d
  else d.header.problem "expected end after code names"
termination_by text.utf8ByteSize - c.byte
decreasing_by
  have := Rows.lineEnd_ge text c.byte
  simp only [r,Cursor.row,Row.after]
  omega

end Vive.Source.Headers
