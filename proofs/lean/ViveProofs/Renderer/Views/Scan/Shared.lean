-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Delivery
import ViveProofs.Renderer.Views.Paint.State

/-! Physical and projected slots agree on the parameter prefix. -/
namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan
open C.Views.Counted (operand constant bump)

variable {n : Nat} {s t : Slots}

abbrev Shared (n : Nat) (real target : Slots) := Program.PrefixEq n target real

theorem Shared.refl (s : Slots) : Shared n s s := ⟨rfl,fun _ _ => rfl⟩

theorem Shared.skipped (same : Shared n s t) (private_ : n ≤ i) : Shared n s (Paint.slot t i x) := by
  refine ⟨by simpa [Paint.slot] using same.size,fun j lt => ?_⟩
  simpa [Paint.slot,show i ≠ j by omega] using same.cells j lt

theorem Shared.publish (same : Shared n s t) (vars : Vars) (dst : C.Scalar.Place) (x : UInt64) :
    (putWord vars s dst x = none ∧ putWord vars t dst x = none) ∨
    ∃ a b, putWord vars s dst x = some a ∧ putWord vars t dst x = some b ∧ Shared n a b := by
  unfold putWord
  cases scalar? vars dst
  · exact .inl ⟨rfl,rfl⟩
  rename_i i
  simp only [Option.bind_eq_bind,Option.some_bind,same.size]
  by_cases fit : i < t.size
  · simp only [guard,if_pos fit,Option.pure_def,Option.some_bind]
    refine .inr ⟨_,_,rfl,rfl,by simp [same.size],?_⟩
    intro j lt
    by_cases eq : i = j
    · subst j; simp [same.size,fit]
    · simpa [eq] using same.cells j lt
  · exact .inl (by simp [guard,fit])

end ViveProofs.Renderer.Views.Scan
