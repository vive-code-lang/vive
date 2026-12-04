-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.State

/-! The residual bound can be an actual word comparison, an
    unconditional label or part of the following store. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p) (a : Inputs w s p j) (t : Locals)

def checked (p : Plan) (r : Route) (x : UInt64) :=
  if fits r.limit.bound x then r.label (r.writeLane p 0) else p.binding.site.no

include a in
theorem comparison (sample : t.sample = atom x) : Steps find w s ks c.route.limit.steps
    (c.route.label (p.call+1)) t m (checked p c.route x) t m := by
  have row := c.guard_
  unfold C.Views.Mapping.limit at row
  cases mode : c.route.limit <;> rw [mode] at row
  · simp [checked,mode,Limit.bound,fits,Limit.steps,Route.writeLane]
    exact .done
  · simpa [checked,mode,Limit.bound,fits,Limit.steps] using go (find:=find) (s:=s) (m:=m) (t:=t) (ks:=ks) row
  · rename_i max_
    have v := condition ((asWord (sampled c a t sample)).le (asWord (literal max_)))
    unfold ByteCopy.access at v
    apply ByteCopy.motion row rfl
    simp [Block.eval,v,checked,mode,fits,Limit.bound,UInt64.le_iff_toNat_le]

end ViveProofs.Renderer.Views.Mapping
