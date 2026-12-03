-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Order.Compare

/-! Check every feasible preflight failure and every predicate
    outcome in the actual selected nominal specialization. -/
namespace Vive.Core.Reference.Library.Order

open Adapter
private def calculate (k : Case q d) (op : IR.Bin) (a b : Number Mark) : Option (Calculation (env k) op a b) :=
  match op,a,b with
  | .xor,.ref (.raw i),.lit w =>
    if h : w = sign then some ⟨.ref (.biased i),fun _ => by subst w; rfl⟩ else none
  | _,_,_ => none

private def casesFor (q : Operation) (d : Domain) (p : Checked) : Cases (spec q d) (Case q d) Mark Unit p where
  all := (cases_ q d).attach
  covers := List.mem_attach _
  classify := classify q d
  world := env
  pattern k := pattern q k.val
  meaning := describes
  reader k := {calculate := calculate k,compare := compare k}

def certify? (p : Checked) (proc : CheckedProc) (q : Operation) (d : Domain) : Option (Certificate p proc q d) :=
  if h : q.shape proc then ((casesFor q d p).certify? proc).map (Certificate.mk h) else none

end Vive.Core.Reference.Library.Order
