-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Extension

/-! The reference expansion of a parallel instruction introduces a
    dispatch and three worker calls. The internal labels address the
    three calls relative to the dispatch position. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend (parallelInputs)
open Vive.Frontend.Body

private theorem id_keeps {inv : σ → Prop} {step : α → σ → Id (ForInStep σ)} {xs : List α}
    (start : inv initial) (advance : ∀ x state, inv state →
      match (step x state).run with | .done a | .yield a => inv a) :
    inv (forIn xs initial step).run := by
  induction xs generalizing initial with
  | nil => rw [List.forIn_nil]; exact start
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := advance x initial start
    cases tr : step x initial <;> rw [tr] at next
    · exact next
    · exact ih next

private abbrev Capture := MProd (Array String) (MProd Proc (List String))

theorem parallelInputs_expands (p seen args ln) : Expansion p (parallelInputs p seen args ln).1 := by
  simp only [parallelInputs,Id.run,Id.bind_eq,Id.pure_eq]
  apply id_keeps (inv := fun s : Capture => Expansion p s.2.1)
  · exact .refl _
  · intro x s prev
    split <;> rename_i eq <;> split at eq <;> cases eq
    · exact prev.trans (.straight rfl List.prefix_rfl rfl)
    · exact prev

private theorem mapM_count {xs : List α} {f : α → Result β} (h : xs.mapM f = .ok ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    obtain ⟨_,rest,h⟩ := Result.bind_ok h
    cases h
    simp [ih rest]

private theorem hidden (start : Nat) (suffix : String) :
    Internal s!"parallel {start} {suffix}".toList := by
  apply Internal.parallel

theorem appendParallel_expands (h : appendParallel resolve p line args = .ok q) : Expansion p q := by
  unfold appendParallel at h
  obtain ⟨⟨left,rest⟩,_,h⟩ := Result.bind_ok h
  obtain ⟨⟨right,exits⟩,_,h⟩ := Result.bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  rcases left with _ | ⟨l,xs⟩
  · contradiction
  rcases right with _ | ⟨r,ys⟩
  · contradiction
  obtain ⟨lines,mapped,h⟩ := Result.bind_ok h
  have count : lines.length = 4 := mapM_count mapped
  cases h
  have before := parallelInputs_expands p [] xs line
  have after := parallelInputs_expands (parallelInputs p [] xs line).1 xs ys line
  refine (before.trans after).trans (.append _ lines.toArray _ ?_)
  simp only [List.mem_reverse, List.forall_mem_cons]
  change lines.toArray.size = 4 at count
  rw [count]
  refine ⟨?_,?_,?_,by simp⟩
  all_goals exact ⟨hidden ..,by simp,by simp⟩

end ViveProofs.CoreSyntax.Body
