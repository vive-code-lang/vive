-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Calls
import ViveProofs.CoreSyntax.Body.Parallel

/-! Every successful physical statement extends the emitted code. The
    authored label belongs to the beginning of the expansion, including
    for tail calls, variant matching and parallel calls. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend.Body

private theorem arm (name : String) (base i : Nat) :
    Internal s!"case of {name} ({base},{i})".toList := by
  apply Internal.arm

private theorem marked (p : Proc) (line : Line) (name : String) (generated : Internal name.toList) :
    Expansion p {p with labels := (name,p.body.size) :: p.labels, body := p.body.push line} := by
  refine ⟨rfl,by simp,[(name,p.body.size)],rfl,?_⟩
  simp [Generated]
  exact generated

theorem matchValue_expands (h : Syntax.Variants.matchValue records p line name args = .ok q) : Expansion p q := by
  unfold Syntax.Variants.matchValue at h
  simp only [pure_bind,bind_pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨arms,_,h⟩ := Result.bind_ok h
  split at h <;> try contradiction
  apply forIn_keeps (inv := Expansion p) (.refl _) _ h
  intro x state prev tr ok
  cases ok
  exact prev.trans (marked _ _ _ (arm ..))

private theorem tail (start : Nat) (q : Proc) (yes no : Line) :
    Expansion q {q with
      labels := (s!"tail refusal {start}",q.body.size+1) :: (s!"tail success {start}",q.body.size) :: q.labels
      body := q.body ++ #[yes,no]} := by
  refine Expansion.append _ _ [(s!"tail refusal {start}",q.body.size+1),(s!"tail success {start}",q.body.size)] ?_
  simp only [List.forall_mem_cons]
  refine ⟨?_,?_,by simp⟩
  all_goals exact ⟨by apply Internal.tail,by simp,by simp⟩

theorem appendStatement_expands (h : appendStatement resolve records p line = .ok q) : Expansion p q := by
  unfold appendStatement at h
  simp only [pure_bind,bind_pure] at h
  split at h
  · obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h
    exact Expansion.push ..
  · exact matchValue_expands h
  · cases h
    exact .straight rfl (by simp [List.append_assoc]) rfl
  · exact appendInstruction_expands h
  · exact appendParallel_expands h
  · obtain ⟨⟨_,_⟩,_,h⟩ := Result.bind_ok h
    dsimp only at h
    split at h
    · obtain ⟨_,_,h⟩ := Result.bind_ok h
      exact appendParallel_expands h
    · cases h
  · obtain ⟨called,first,h⟩ := Result.bind_ok h
    cases h
    exact (appendInstruction_expands first).trans (tail ..)
  · split at h
    · cases h
    split at h
    · split at h
      · obtain ⟨_,_,h⟩ := Result.bind_ok h
        split at h <;> cases h
        exact .straight rfl List.prefix_rfl rfl
      · cases h
    · cases h
  · contradiction
  · split at h
    · split at h
      · obtain ⟨_,_,h⟩ := Result.bind_ok h
        exact appendInstruction_expands h
      · cases h
    · split at h
      · cases h
      · exact appendInstruction_expands h
  · cases h; exact .refl _

end ViveProofs.CoreSyntax.Body
