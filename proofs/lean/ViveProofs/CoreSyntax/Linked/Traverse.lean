-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Clauses
import Vive.Core.Result.Lists

/-! Successful list traversals admit every input. A collected
    output belongs to a batch returned for an actual input. -/
namespace ViveProofs.CoreSyntax.Linked
open Header (bind_iff)

def Admits (f : α → Except String β) (xs : List α) := ∀ x ∈ xs, ∃ y, f x = .ok y

theorem mapped (f : α → Except String β) (xs : List α) (h : xs.mapM f = .ok ys) :
    Admits f xs ∧ (∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = .ok y) := by
  refine ⟨?_,fun _ => Vive.Core.Result.mapM_mem_iff h⟩
  intro x mem
  obtain ⟨y,_,made⟩ := Vive.Core.Result.mapM_keeps h mem
  exact ⟨y,made⟩

theorem expanded (f : α → Except String (List β)) (xs : List α) (h : xs.flatMapM f = .ok ys) :
    Admits f xs ∧ (∀ y, y ∈ ys ↔ ∃ x ∈ xs, ∃ group, f x = .ok group ∧ y ∈ group) := by
  induction xs generalizing ys with
  | nil => cases h; simp [Admits]
  | cons x xs ih =>
    simp only [List.flatMapM_cons,bind_iff,pure,Except.pure,Except.ok.injEq] at h
    obtain ⟨part,first,rest,next,rfl⟩ := h
    obtain ⟨all,each⟩ := ih next
    constructor
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | after
      · exact ⟨_,first⟩
      · exact all a after
    · intro y
      simp [each,first]

end ViveProofs.CoreSyntax.Linked
