-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Emission
import ViveProofs.CoreSyntax.Linked.Traverse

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

theorem parallelInputs_emits (p seen args ln) : Emission ln p (parallelInputs p seen args ln).1 := by
  simp only [parallelInputs,Id.run,Id.bind_eq,Id.pure_eq]
  apply id_keeps (inv := fun s : Capture => Emission ln p s.2.1)
  · exact .same _
  · intro x s prev
    split <;> rename_i eq <;> split at eq <;> cases eq
    · exact prev.trans (.straight rfl (.nil _) rfl)
    · exact prev

theorem parallelInputs_expands (p seen args ln) : Expansion p (parallelInputs p seen args ln).1 :=
  (parallelInputs_emits p seen args ln).toExpansion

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

theorem appendParallel_emits (h : appendParallel resolve p line args = .ok q) : Emission line p q := by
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
  have before := parallelInputs_emits p [] xs line
  have after := parallelInputs_emits (parallelInputs p [] xs line).1 xs ys line
  have sites : ∀ row ∈ lines.toArray.toList, Stamp line row := by
    intro row mem
    obtain ⟨words,heads,run⟩ := ((Linked.mapped _ _ mapped).2 row).mp mem
    have ne : words ≠ ["fault"] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at heads
      rcases heads with rfl | rfl | rfl | rfl
      · exact different "parallel dispatch" (by decide)
      all_goals exact different "call" (by decide)
    have stamp : Stamp line {line with content := .text words} := .generated rfl ne
    split at run
    · exact stamp.trans (resolve_stamp run)
    · cases run; exact stamp
  refine (before.trans after).trans ⟨.append _ lines.toArray _ ?_,.append sites⟩
  simp only [List.mem_reverse, List.forall_mem_cons]
  change lines.toArray.size = 4 at count
  rw [count]
  refine ⟨?_,?_,?_,by simp⟩
  all_goals exact ⟨hidden ..,by simp,by simp⟩

theorem appendParallel_expands (h : appendParallel resolve p line args = .ok q) : Expansion p q :=
  (appendParallel_emits h).toExpansion

end ViveProofs.CoreSyntax.Body
