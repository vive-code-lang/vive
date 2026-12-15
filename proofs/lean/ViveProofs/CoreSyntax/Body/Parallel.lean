-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Emission
import Vive.Core.Result.Lists

/-! The reference expansion of a parallel instruction introduces a
    dispatch and three worker calls. The internal labels address the
    three calls relative to the dispatch position. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend (parallelInputs)
open Vive.Frontend.Body

theorem parallelInputs_emits (p seen args ln) : Emission ln p (parallelInputs p seen args ln).1 := by
  unfold parallelInputs
  split <;> try exact .same _
  cases parallelInputs.collect .. with
  | mk fresh _ =>
    dsimp only
    split
    · exact .same _
    · exact .straight rfl (.nil _) rfl

theorem parallelInputs_expands (p seen args ln) : Expansion p (parallelInputs p seen args ln).1 :=
  (parallelInputs_emits p seen args ln).toExpansion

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
  obtain ⟨a,ha,h⟩ := Result.bind_ok h
  obtain ⟨b,hb,h⟩ := Result.bind_ok h
  cases h
  have before := parallelInputs_emits p [] xs line
  have after := parallelInputs_emits (parallelInputs p [] xs line).1 xs ys line
  refine (before.trans after).trans ⟨.append _ _ _ ?_,.append ?_⟩
  · simp only [List.mem_reverse, List.forall_mem_cons]
    refine ⟨?_,?_,?_,by simp⟩
    all_goals exact ⟨hidden ..,by simp,by simp⟩
  · intro row mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact .generated rfl (different "parallel dispatch" (by decide))
    · exact .generated (resolve_stamp ha).1 (different "call" (by decide))
    all_goals exact .generated (resolve_stamp hb).1 (different "call" (by decide))

theorem appendParallel_expands (h : appendParallel resolve p line args = .ok q) : Expansion p q :=
  (appendParallel_emits h).toExpansion

end ViveProofs.CoreSyntax.Body
