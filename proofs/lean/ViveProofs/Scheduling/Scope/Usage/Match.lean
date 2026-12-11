-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Place
import ViveProofs.Scheduling.Scope.Usage.Branches

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open Effects.Generation (Relates)
open scoped ViveProofs.Scheduling.Scope.Usage

abbrev Arm := Token × Array Token × Token × Expr

private abbrev pathOf (arm : Arm) := ofExpr arm.2.2.2

private abbrev chosen (ty : Ty) (result : Var) (arm : Arm) : Solve Bool := do
  let (tag,names,_,v) := arm
  bindOutcomeFields tag names ty
  discard <| Elaboration.expression v (some result)
  stored v
  return false

variable {arms : Array Arm}

private theorem picked
    (ih : ∀ result tag names mark v, (tag,names,mark,v) ∈ arms → Checks (ofExpr v) (Elaboration.expression v (some result)))
    (x : {x // x ∈ arms}) : Controls (pathOf x.val) (chosen ty result x.val) := by
  obtain ⟨⟨tag,names,mark,e⟩,mem⟩ := x
  have good := Checks.forget (ih result tag names mark e mem)
  unfold pathOf chosen
  dsimp only
  refine Checks.controls ?_ ?_
  · repeat' first | exact good | usage_step
  · yields

private theorem choices
    (ih : ∀ result tag names mark v, (tag,names,mark,v) ∈ arms → Checks (ofExpr v) (Elaboration.expression v (some result))) :
    Checks (choice (arms.toList.map pathOf)) (Elaboration.branches site arms.attach fun x => chosen ty result x.val) := by
  have each : ∀ (x : {a : Arm // a ∈ arms}), x ∈ arms.attach → Controls (pathOf x.val) (chosen ty result x.val) := by
    intro x _
    with_reducible exact @picked arms ty result ih x
  have ok := @branches_checks {a : Arm // a ∈ arms} (fun x => chosen ty result x.val) (fun x => pathOf x.val) site arms.attach each
  simp only [Array.toList_attach,List.map_attachWith,List.attach_map_val] at ok
  exact ok

set_option maxHeartbeats 320000 in
theorem match_checks (t : Token) (x : Expr) (arms : Array Arm)
    (input : ∀ ctx, Checks (ofExpr x) (Elaboration.expression x ctx))
    (cases_ : ∀ result tag names mark v, (tag,names,mark,v) ∈ arms → Checks (ofExpr v) (Elaboration.expression v (some result))) :
    Checks (ofExpr (.matchValue t x arms)) (matchExpr t x arms expected) := by
  rw [match_paths]
  unfold matchExpr
  simp only [bind_pure,pure_bind]
  repeat' first
    | exact input _
    | with_reducible apply choices cases_
    | usage_step

end ViveProofs.Scheduling.Scope.Usage
