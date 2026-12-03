-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.Program
import ViveProofs.Renderer.Shared.Release
import ViveProofs.Renderer.Scope.Actions

/-! Compound statements read and update objects through the active
    address map. A step preserves all cells outside its range. -/
namespace ViveProofs.Renderer.Shared
open Vive.C.Scalar Vive.C.Scalar.Shared
variable {f : Frame} {addr : Address} {code : Fragment} {heap : Store}

theorem put_view (sep : Distinct f) (heap : Store) (i : Nat) (x : Cell) :
    f.view (put heap (f.slot i) x) = put (f.view heap) i x := by
  funext j
  by_cases eq : i = j
  · subst j; simp [Frame.view,put]
  · have other : f.slot i ≠ f.slot j := fun h => eq (sep h)
    simp [Frame.view,put,eq,other]

private def projection (sep : Distinct f) (addr : Address) : Scoped.Projection where
  inner := f.resolve addr
  outer := addr
  cut := f.view
  allows _ := True
  here _ _ := rfl
  assigned s x _ := put_view sep s _ x

theorem flow (sep : Distinct f) :
    code.exec addr (f.view heap) ops = (code.exec (f.resolve addr) heap ops).map f.project :=
  (projection sep addr).flow (fun _ _ _ _ => True.intro)

private theorem target {obj : Object} (hit : Vive.C.Scalar.Peeling.target (f.resolve addr) obj = some i) :
    ∃ j, f.slot j = i := by
  cases obj with
  | temp => cases hit
  | outer p => exact ⟨addr p,Option.some.inj hit⟩

private theorem writes (a : Action) (hit : Vive.C.Scalar.Peeling.writes (f.resolve addr) a = some i) :
    ∃ j, f.slot j = i := by
  cases a <;> first | exact target hit | cases hit

theorem effects (ok : Valid f heap) (ran : code.exec (f.resolve addr) heap ops = some out) :
    Valid f out.store ∧ Protects f heap out.store := by
  have result := Peeling.effects (p := fun i => ∃j, f.slot j = i) (fun a _ _ h => writes a h) ran
  refine ⟨⟨ok.distinct,?_⟩,?_⟩
  · intro i outside
    have typ := congrFun result.typed i
    simpa [Peeling.kinds,ok.bounded i outside] using typ
  · intro i off
    exact result.keeps i (fun ⟨j,eq⟩ => off j eq)

end ViveProofs.Renderer.Shared
