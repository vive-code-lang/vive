-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.RecordIndex
import Vive.Analysis.Indexed.Tables
import Vive.Core.Dependents
import Vive.Core.Check.DeclarationOrder

namespace Vive.Core.Typing.Nominals
open TypeGrowth (Vertex)

/-- Keep the record index lazy until a field needs a nominal lookup. -/
@[noinline] private def atRecord (names : Thunk (RecordIndex rs)) (n : String) :=
  names.get.val n

/-- Admission prepends growth edges. Typing visits them in source order. -/
def dependencies (rs : List Record) :=
  (Check.NominalGrowth.edges rs (atRecord (RecordIndex.prepare rs))).reverse

def order (rs : List Record) :=
  Analysis.Indexed.positions rs.reverse Record.name

/-- Acyclic declarations usually arrive in dependency order. Check that
    ranking once. On recursive layouts only growing edges need a path test. -/
def admits (rs : List Record) :=
  let es := dependencies rs
  if !es.any (·.grows) then true else
  let indices := order rs
  let r := fun (v : Vertex) => indices.getD v.1 0
  if es.all (fun e => decide (r e.src + (if e.grows then 1 else 0) ≤ r e.dst)) then true else
  let back := Dependents.predecessors (es.map fun e => (e.src,e.dst))
  es.all fun e => !e.grows || !(Analysis.Reachable.visit back {} [e.src]).contains e.dst

end Vive.Core.Typing.Nominals
