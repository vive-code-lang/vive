-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Comments

/-! The private type solver reads one standalone statement at a time.
    Keep any following rows joined by block comments in the same text
    so its token scanner sees each complete comment and its closing
    row. A span carries the original line number of its first row. -/
namespace Vive.Source.Comments

abbrev Spans := List (String × Nat)

def gather (mask : Std.HashSet Nat) (r : Rows.Row) (rest : Option String.Pos × Spans) :
    Option String.Pos × Spans :=
  let stop := rest.1.getD r.slice.stopPos
  if mask.contains r.number then (some stop,rest.2)
  else (none, (r.slice.str.extract r.slice.startPos stop,r.number) :: rest.2)

def spans (src : String) : Spans :=
  ((Rows.all src).foldr (gather (hidden src)) (none,[])).2

end Vive.Source.Comments
