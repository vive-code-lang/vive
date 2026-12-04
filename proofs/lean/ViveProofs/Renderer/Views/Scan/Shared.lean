-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Program
import ViveProofs.Renderer.Views.Paint.State

/-! The physical helper and the comparison projection agree on the
    parameter prefix. A caller restores only this prefix, so the
    states reunite when the helper returns. -/
namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan
open C.Views.Counted (operand constant bump)

variable {n : Nat} {s t : Slots}

structure Shared (n : Nat) (s t : Slots) : Prop where
  size : s.size = t.size
  parameters : ∀ j < n, s[j]? = t[j]?

theorem Shared.refl (s : Slots) : Shared n s s := ⟨rfl,fun _ _ => rfl⟩

theorem Shared.skipped (same : Shared n s t) (private_ : n ≤ i) : Shared n s (Paint.slot t i x) := by
  refine ⟨by simpa [Paint.slot] using same.size,fun j lt => ?_⟩
  simpa [Paint.slot,show i ≠ j by omega] using same.parameters j lt

theorem Shared.publish (same : Shared n s t) (vars : Vars) (dst : C.Scalar.Place) (x : UInt64) :
    (putWord vars s dst x = none ∧ putWord vars t dst x = none) ∨
    ∃ a b, putWord vars s dst x = some a ∧ putWord vars t dst x = some b ∧ Shared n a b := by
  unfold putWord
  cases number? vars dst
  · exact .inl ⟨rfl,rfl⟩
  rename_i i
  simp only [Option.bind_eq_bind,Option.some_bind,same.size]
  by_cases fit : i < t.size
  · simp only [guard,if_pos fit,Option.pure_def,Option.some_bind]
    refine .inr ⟨_,_,rfl,rfl,by simp [same.size],?_⟩
    intro j lt
    by_cases eq : i = j
    · subst j; simp [same.size,fit]
    · simpa [eq] using same.parameters j lt
  · exact .inl (by simp [guard,fit])

theorem Shared.restore (same : Shared n s t) (enough : bindings.length ≤ n) :
    Call.restore caller s bindings = Call.restore caller t bindings := by
  unfold Call.restore
  congr 1
  funext i
  cases hit : bindings.zipIdx.find? (fun (r,_) => r.slot == i.val && r.writes)
  · rfl
  rename_i found
  obtain ⟨r,k⟩ := found
  have row := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
  have lt := (List.getElem?_eq_some_iff.mp row).1
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,same.parameters k (by omega)]

def Returning (n : Nat) (ks : List Program.Saved) :=
  ∃ top tail, ks = top::tail ∧ top.routes.length ≤ n

theorem Shared.leave (same : Shared n s t) (back : Returning n ks) :
    Program.leave ok s m ks = Program.leave ok t m ks := by
  obtain ⟨_,_,rfl,len⟩ := back
  simp only [Program.leave,same.restore len]

end ViveProofs.Renderer.Views.Scan
