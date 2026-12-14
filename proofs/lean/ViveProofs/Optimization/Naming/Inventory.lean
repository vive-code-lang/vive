-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Builder

/-! The entry and edge definitions contributing to a fixed input. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
def Keeps (i : Nat) (xs : List (Nat × Definition)) := ∀ v, (i,v) ∉ xs

def Unwritten (i : Nat) (e : SiteEffects) := Keeps i e.success ∧ Keeps i e.refusal

@[simp] theorem keeps_nil : Keeps i [] := by simp [Keeps]

@[simp] theorem keeps_cons : Keeps i ((j,v)::xs) ↔ i ≠ j ∧ Keeps i xs := by
  unfold Keeps
  simp only [List.mem_cons,Prod.mk.injEq,not_or,forall_and]
  simp

private def clear (seeds : Array Bool) (writes : List (Nat × Definition)) :=
  writes.foldl (fun flags item => flags.set! item.1 false) seeds

private theorem clear_iff (xs) (seeds : Array Bool) :
    (clear seeds xs)[i]? = some true ↔ seeds[i]? = some true ∧ Keeps i xs := by
  induction xs generalizing seeds with
  | nil => simp [clear]
  | cons pair xs ih =>
    obtain ⟨j,v⟩ := pair
    change (clear (seeds.set! j false) xs)[i]? = _ ↔ _
    rw [ih,keeps_cons,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
    by_cases eq : i = j
    · subst j; split <;> simp_all
    simp [eq,Ne.symm eq]

private def erase (seeds : Array Bool) (e : SiteEffects) := clear (clear seeds e.success) e.refusal

private theorem erase_def (entry : Array Bool) (effects : Array SiteEffects) :
    unchangedInputs entry effects = effects.toList.foldl erase entry := by
  rw [Array.foldl_toList]
  rfl

theorem fixed_iff (entry : Array Bool) (effects : Array SiteEffects) :
    (unchangedInputs entry effects)[i]? = some true ↔ entry[i]? = some true ∧ ∀ e ∈ effects, Unwritten i e := by
  rw [erase_def]
  have fact (es : List SiteEffects) (flags : Array Bool) :
      (es.foldl erase flags)[i]? = some true ↔ flags[i]? = some true ∧ ∀ e ∈ es, Unwritten i e := by
    induction es generalizing flags with
    | nil => simp
    | cons a es ih =>
      simp only [List.foldl_cons,ih,erase,clear_iff,List.forall_mem_cons,Unwritten,and_assoc]
  simpa using fact effects.toList entry

end ViveProofs.Optimization.Naming
