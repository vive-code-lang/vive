-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Generation.Solver

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

/-- A successful iteration visits the rest of the array. -/
def Yields (m : Solve (ForInStep β)) :=
  ∀ {q x z}, ¬ Reads m q (.done x) z

namespace Records

private theorem list_each' {event : α → Prop} (xs : List α) (f : (x : α) → x ∈ xs → β → Solve (ForInStep β))
    (h : ∀ x mem b, Records (event x) (f x mem b)) (next : ∀ x mem b, Yields (f x mem b)) (b : β) :
    Records (∃ x ∈ xs, event x) (forIn' xs b f) := by
  induction xs generalizing b with
  | nil => simpa only [List.forIn'_nil,List.not_mem_nil,false_and,exists_false] using pure b
  | cons x xs ih =>
    rw [List.forIn'_cons]
    constructor
    intro q y u ok
    obtain ⟨step,z,first,rest⟩ := (reads_bind ..).mp ok
    cases step with
    | done _ => exact (next _ _ _ first).elim
    | yield acc =>
      have tail := ih (fun v _ => f v (by simp_all)) (fun v _ b => h v _ b) (fun v _ b => next v _ b) acc
      simpa using ((h ..).success first).then (tail.success rest)

theorem each' {event : α → Prop} (xs : Array α) (f : (x : α) → x ∈ xs → β → Solve (ForInStep β))
    (h : ∀ x mem b, Records (event x) (f x mem b)) (next : ∀ x mem b, Yields (f x mem b)) (b : β) :
    Records (∃ x ∈ xs, event x) (forIn' xs b f) := by
  have step := list_each' xs.toList (fun v mem => f v (by simpa using mem))
    (fun v _ b => h v _ b) (fun v _ b => next v _ b) b
  rw [Array.forIn'_toList] at step
  simpa only [Array.mem_toList] using step

theorem each {event : α → Prop} (xs : Array α) (f : α → β → Solve (ForInStep β))
    (h : ∀ x ∈ xs, ∀ b, Records (event x) (f x b)) (next : ∀ x ∈ xs, ∀ b, Yields (f x b)) (b : β) :
    Records (∃ x ∈ xs, event x) (forIn xs b f) :=
  each' xs (fun x _ => f x) h next b

end Records

theorem branches_records {event : α → Prop} (site : Site) (xs : Array α) (action : α → Solve Bool)
    (h : ∀ x ∈ xs, Records (event x) (action x)) :
    Records (∃ x ∈ xs, event x) (branches site xs action) := by
  unfold branches
  apply Records.before Records.get
  intro q
  apply Records.after
  · apply Records.each
    · intro x mem b
      apply Records.before
      · preserves_scopes
      intro _
      apply Records.after (nested_records (h x mem))
      intro _
      preserves_scopes
    · intro x mem b
      cases b <;> simp [Yields, ViveProofs.Parser.reads_ite]
  · intro _
    preserves_scopes


theorem branches_attach {event : α → Prop} (site : Site) (xs : Array α)
    (action : {x // x ∈ xs} → Solve Bool) (h : ∀ x, Records (event x.val) (action x)) :
    Records (∃ x ∈ xs, event x) (branches site xs.attach action) := by
  simpa using branches_records (event := fun a => event a.val) site xs.attach action (fun x _ => h x)

end ViveProofs.Effects.Generation
