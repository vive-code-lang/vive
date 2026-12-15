-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Rows
import Vive.C.Views.Mapping.Limits
import Vive.C.Views.Mapping.Shape

/-! Bind the variables and labels of the packed element loop to its
    scalar expansion. The two paths process the same helper arguments,
    widths, byte orders and refusal continuations. -/
namespace Vive.C.Views.Mapping

def layout (w : Worker) (r : Route) (p : Plan) :=
  r.label 0 = p.fallback ∧ p.source.bytes = p.guard_.iw ∧ p.target.bytes = p.guard_.ow ∧
  r.sample = .name p.binding.sample ∧ p.guard_.bound.all (fun (key,_) => p.binding.captured.any (fun (_,c) => c == key)) ∧
  w.vars.all (fun v => v.name != "i" && v.name != "value" && v.name != "lane")
instance : Decidable (layout w r p) := by unfold layout; infer_instance

structure Check (find : Program.Resolver) (w : Worker) (p : Plan) where
  route : Route
  method : Method find w p
  helper : Method.read find w p = some method
  places : Layout w route p.guard_
  vars : layout w route p
  start : initial w route p
  cap : capture w route p
  callee : invoke w route p
  steps : writes w route p
  finish : publication w route p
  path : eligible method
  matched : Facts.compatible method route

def check? (find : Program.Resolver) (w : Worker) (p : Plan) : Option (Check find w p) := do
  let r ← propose p w
  let loc ← layout? w r p.guard_
  let ⟨method,helper⟩ ← (Method.read find w p).attach
  Analysis.Premises.construct? (Check.mk r method helper loc.down)

end Vive.C.Views.Mapping
