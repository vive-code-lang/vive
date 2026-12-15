-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.RecordIndex
import Vive.Analysis.Indexed.Tables
import Vive.Core.Check.DeclarationOrder

namespace Vive.Core.Typing.Nominals
open TypeGrowth (Vertex)

/-- Admission prepends growth edges. Typing visits them in source order. -/
def dependencies (rs : List Record) :=
  let names := RecordIndex.prepare rs
  (Check.NominalGrowth.edges rs fun n => names.get.val n).reverse

def order (rs : List Record) :=
  Analysis.Indexed.positions rs.reverse Record.name

/-- Acyclic declarations usually arrive in dependency order. Check that
    ranking once. Use the indexed component check for other layouts. -/
def admits (rs : List Record) :=
  let es := dependencies rs
  if !es.any (·.grows) then true else
  let indices := order rs
  let r := fun (v : Vertex) => indices.getD v.1 0
  if es.all (fun e => decide (r e.src + (if e.grows then 1 else 0) ≤ r e.dst)) then true else
  (TypeGrowth.first? es).isNone

end Vive.Core.Typing.Nominals
