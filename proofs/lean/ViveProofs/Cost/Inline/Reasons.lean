-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Waiting
import Vive.Core.Check.NominalGrowth

/-! Each unsuccessful field read refers to a missing nominal name in the original syntax of the record, including a parameter chosen through a generic record. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

open Check (recordDeps)

mutual
  theorem reason (h : params known ty = .error name) : known.contains name = false ∧ name ∈ recordDeps ty := by
    cases ty <;> simp only [params] at h <;> try contradiction
    case named n ts =>
      rw [Check.NominalGrowth.appliedDeps]
      split at h
      · rename_i absent
        cases h
        exact ⟨by simp [Std.HashMap.contains_eq_isSome_getElem?,absent],List.mem_cons_self⟩
      obtain ⟨no,inside⟩ := reasons h
      exact ⟨no,List.mem_cons_of_mem _ inside⟩
    all_goals rw [recordDeps,Check.collectDeps,Ty.foldNamed,Ty.foldTerms.eq_def]; exact reason h
  termination_by sizeOf ty

  theorem reasons (h : arguments known ts flags = .error name) :
      known.contains name = false ∧ name ∈ ts.flatMap recordDeps := by
    cases ts <;> cases flags <;> simp only [arguments,List.flatMap_cons] at h ⊢ <;> try contradiction
    rename_i t ts flag flags
    cases flag <;> simp only [arguments] at h
    · obtain ⟨no,member⟩ := reasons h
      exact ⟨no,List.mem_append_right _ member⟩
    cases first : params known t <;> simp only [first,bind,Except.bind] at h
    · cases h
      obtain ⟨no,member⟩ := reason first
      exact ⟨no,List.mem_append_left _ member⟩
    cases later : arguments known ts flags <;> rw [later] at h <;> cases h
    obtain ⟨no,member⟩ := reasons later
    exact ⟨no,List.mem_append_right _ member⟩
  termination_by sizeOf ts
end

private theorem failed {xs : List α} {f : α → Result β} (h : xs.mapM f = .error e) : ∃ x ∈ xs, f x = .error e := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases a : f x <;> simp only [a,bind,Except.bind] at h
    · cases h; exact ⟨x,List.mem_cons_self,a⟩
    cases b : xs.mapM f <;> rw [b] at h <;> cases h
    obtain ⟨y,m,read⟩ := ih b
    exact ⟨y,List.mem_cons_of_mem _ m,read⟩

theorem suspends (hit : inspect known r = .error name) : known.contains name = false ∧ name ∈ deps r := by
  unfold inspect at hit
  cases h : r.fields.mapM (params known ·.ty) <;> rw [h] at hit <;> cases hit
  obtain ⟨f,m,read⟩ := failed h
  obtain ⟨no,inside⟩ := reason read
  exact ⟨no,List.mem_flatMap.mpr ⟨f,m,inside⟩⟩

/-- Each waiting row needs the potential provider it is stored under.
    Installing that provider pays for the next attempt. -/
def Blocked (rows : Array Record) (known : Known) (w : Waiting rows.size) :=
  ∀ name i, i ∈ w.getD name [] → known.contains name = false ∧ name ∈ deps rows[i]

theorem Blocked.delayed (ok : Blocked rows known w) (i : Fin rows.size)
    (wait : inspect known rows[i] = .error name) : Blocked rows known (delay w name i) := by
  intro n x mem
  rw [Inline.delayed] at mem
  split at mem
  · subst n
    rcases List.mem_cons.mp mem with rfl|old
    · exact suspends wait
    exact ok _ _ old
  exact ok _ _ mem

theorem Blocked.delivered (ok : Blocked rows known w) (name flags) :
    Blocked rows (known.insert name flags) (w.erase name) := by
  intro n i h
  rw [erased] at h
  split at h <;> try contradiction
  rename_i diff
  obtain ⟨absent,record⟩ := ok _ _ h
  exact ⟨by simp [Std.HashMap.contains_insert,diff,absent],record⟩

end ViveProofs.Cost.Inline
