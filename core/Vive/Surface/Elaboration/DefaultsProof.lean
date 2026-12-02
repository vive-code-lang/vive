-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Solver
import Vive.Surface.Elaboration.UnificationProof

/-! A conversion constrains an otherwise undetermined operand. Whether it
    was undetermined is relative to all equations before the defaults. -/
namespace Vive.Surface.Elaboration.Defaults
open Unification

def Unassigned (prior : Meaning) (i : Var) := ¬∃ ty, ∀ σ, prior σ → σ i = ty

def WithHints (prior : Meaning) (xs : Array Conversion) (σ : Assignment) :=
  prior σ ∧ ∀ h ∈ xs.toList, Unassigned prior h.2.2.1 → σ h.2.2.1 = h.2.2.2

private theorem unknown_iff (h : Represents s p) (v : Var) :
    (s.typeOf v).1.isNone ↔ Unassigned p v := by
  simp only [Unassigned, ← h.typeOf]
  cases (s.typeOf v).1 <;> simp

private theorem collected (h : Represents s prior) (cs : List Conversion) (pending : List Conversion) :
    let result := cs.foldl collect (s,pending)
    result.1.size = s.size ∧ Represents result.1 prior ∧
    ∀ d, d ∈ result.2 ↔ d ∈ pending ∨ d ∈ cs ∧ Unassigned prior d.2.2.1 := by
  induction cs generalizing s pending with
  | nil => exact ⟨rfl,h,by simp⟩
  | cons d cs ih =>
    have sz : (s.typeOf d.2.2.1).2.size = s.size := (s.forest.find _).trace.size
    have same : Represents (s.typeOf d.2.2.1).2 prior := h.root _
    have selected := unknown_iff h d.2.2.1
    simp only [List.foldl_cons,collect]
    cases pair : s.typeOf d.2.2.1 with
    | mk found t =>
      simp only [pair] at sz same selected
      dsimp only
      split
      · next yes =>
        obtain ⟨size,models,mem⟩ := ih same (d::pending)
        refine ⟨size.trans sz,models,fun k => ?_⟩
        rw [mem]
        simp only [List.mem_cons]
        by_cases e : k = d
        · subst k; simp [selected.mp yes]
        · simp [e]
      · next no =>
        obtain ⟨size,models,mem⟩ := ih same pending
        refine ⟨size.trans sz,models,fun k => ?_⟩
        rw [mem]
        simp only [List.mem_cons]
        by_cases e : k = d
        · subst k; simp [show ¬Unassigned prior d.2.2.1 from fun bad => no (selected.mpr bad)]
        · simp [e]

private theorem apply_correct (h : Represents s prior) (c : Conversion) (scope : c.2.2.1 < s.size) :
    Decides s.size (fun σ => prior σ ∧ σ c.2.2.1 = c.2.2.2) (apply s c) := by
  obtain ⟨path,site,v,ty⟩ := c
  have core := h.solve (.exact v ty) scope
  unfold apply
  dsimp only
  cases result : s.solve (.exact v ty) <;> rw [result] at core <;> exact core

theorem solve_correct (h : Represents s prior) (cs : Array Conversion)
    (scope : ∀ c ∈ cs.toList, c.2.2.1 < s.size) : Decides s.size (WithHints prior cs) (solve s cs) := by
  have selected := collected h cs.toList []
  rw [Array.foldl_toList] at selected
  unfold solve
  cases pair : cs.foldl collect (s,[]) with
  | mk t todo =>
    rw [pair] at selected
    obtain ⟨size,model,items⟩ := selected
    have chose (d : Conversion) : d ∈ todo.reverse ↔ d ∈ cs.toList ∧ Unassigned prior d.2.2.1 := by
      simpa using items d
    change t.size = s.size at size
    have bounds (c : Conversion) (member : c ∈ todo.reverse) : c.2.2.1 < t.size :=
      size.symm ▸ scope c ((chose c).mp member).1
    have decided := fold_decides (goal := fun h σ => σ h.2.2.1 = h.2.2.2)
      (allocated := fun n h => h.2.2.1 < n) apply_correct model todo.reverse bounds
    rw [size] at decided
    exact decided.change (by intro σ; simp only [WithHints,chose,and_imp])

end Vive.Surface.Elaboration.Defaults
