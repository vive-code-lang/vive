-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Route
import Vive.C.Views.Mapping.Method

/-! Bind the variables and labels of the packed element loop to its
    scalar expansion. The two paths process the same helper arguments,
    widths, byte orders and refusal continuations. -/
namespace Vive.C.Views.Mapping

def layout (w : Worker) (r : Route) (p : Plan) :=
  r.label 0 = p.fallback ∧ p.source.bytes = p.guard_.iw ∧ p.target.bytes = p.guard_.ow ∧
  r.sample = .name p.binding.sample ∧ p.guard_.bound.all (fun (key,_) => p.binding.captured.any (fun (_,c) => c == key)) ∧
  w.vars.all (fun v => v.name != "i" && v.name != "value")
instance : Decidable (layout w r p) := by unfold layout; infer_instance

def lanes (w : Worker) (r : Route) (p : Plan) :=
  (∀ i ∈ List.range p.source.bytes, reads w r p i) ∧ (∀ i ∈ List.range p.target.bytes, writes w r p i)
instance : Decidable (lanes w r p) := by unfold lanes; infer_instance

structure Check (find : Program.Resolver) (w : Worker) (p : Plan) where
  route : Route
  chosen : propose p w = some route
  method : Method find w p
  helper : Method.read find w p = some method
  places : Copy.Layout w route.spec p.base
  vars : layout w route p
  start : initial w route p
  cap : capture w route p
  callee : invoke w route p
  guard_ : limit w route p
  steps : lanes w route p
  finish : publication w route p
  plain : p.faster = none
  matched : p.binding.maximum = route.limit.bound

def check? (find : Program.Resolver) (w : Worker) (p : Plan) : Option (Check find w p) := do
  if loop : (propose p w).isSome then
    let r := (propose p w).get loop
    let loc ← Copy.layout? w r.spec p.base
    if head_ : layout w r p ∧ initial w r p ∧ capture w r p then
      if call : invoke w r p ∧ limit w r p then
        if rest : lanes w r p ∧ publication w r p ∧ p.faster = none ∧ p.binding.maximum = r.limit.bound then
          if kernel : (Method.read find w p).isSome then
            return ⟨r,(Option.some_get loop).symm,_,(Option.some_get kernel).symm,loc.down,head_.1,head_.2.1,
              head_.2.2,call.1,call.2,rest.1,rest.2.1,rest.2.2.1,rest.2.2.2⟩
  none

end Vive.C.Views.Mapping
