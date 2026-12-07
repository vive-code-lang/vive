-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Calls
import ViveProofs.CoreSyntax.Call.Supplied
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

theorem matchValue_emits (h : Syntax.Variants.matchValue records p line name args = .ok q) : Emission line p q := by
  unfold Syntax.Variants.matchValue at h
  simp only [pure_bind,bind_pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨arms,_,h⟩ := Result.bind_ok h
  split at h <;> try contradiction
  apply forIn_keeps (inv := Emission line p) (.same _) _ h
  intro x state prev tr ok
  cases ok
  exact prev.trans ⟨marked _ _ _ (arm ..),.one (.generated rfl (different "case" (by decide)))⟩

theorem matchValue_expands (h : Syntax.Variants.matchValue records p line name args = .ok q) : Expansion p q :=
  (matchValue_emits h).toExpansion

private theorem tail (start : Nat) (q : Proc) (yes no : Line) :
    Expansion q {q with
      labels := (s!"tail refusal {start}",q.body.size+1) :: (s!"tail success {start}",q.body.size) :: q.labels
      body := q.body ++ #[yes,no]} := by
  refine Expansion.append _ _ [(s!"tail refusal {start}",q.body.size+1),(s!"tail success {start}",q.body.size)] ?_
  simp only [List.forall_mem_cons]
  refine ⟨?_,?_,by simp⟩
  all_goals exact ⟨by apply Internal.tail,by simp,by simp⟩

theorem appendStatement_emits (h : appendStatement resolve records p line = .ok q) : Emission line p q := by
  unfold appendStatement at h
  simp only [pure_bind,bind_pure] at h
  split at h
  · obtain ⟨_,read,h⟩ := Result.bind_ok h
    cases h
    exact .push _ ((resolve_stamp read).source (.generated rfl (different "match call" (by decide))))
  · exact matchValue_emits h
  · cases h
    refine .straight rfl ?_ rfl
    apply Writes.push
    · exact .one (.generated rfl (different "inject" (by decide)))
    · exact .generated rfl (different "return" (by decide))
  · exact (appendInstruction_emits h).source (.generated rfl (by cases line.content <;> exact different "call" (by decide)))
  · exact appendParallel_emits h
  · obtain ⟨⟨_,_⟩,_,h⟩ := Result.bind_ok h
    dsimp only at h
    split at h
    · obtain ⟨_,_,h⟩ := Result.bind_ok h
      exact (appendParallel_emits h).source ⟨rfl,id⟩
    · cases h
  · obtain ⟨called,first,h⟩ := Result.bind_ok h
    cases h
    have begin_ : Emission line p called := (appendInstruction_emits first).source (.generated rfl (by cases line.content <;> exact different "call" (by decide)))
    refine begin_.trans ⟨tail ..,.pair ?_ ?_⟩ <;> exact .generated rfl (different "return" (by decide))
  · split at h
    · cases h
    split at h
    · split at h
      · split at h <;> cases h
        exact .straight rfl (.nil _) rfl
      · obtain ⟨_,_,h⟩ := Result.bind_ok h
        split at h <;> cases h
        exact .straight rfl (.nil _) rfl
      · cases h
    · cases h
  · contradiction
  · split at h
    · split at h
      · obtain ⟨_,_,h⟩ := Result.bind_ok h
        exact (appendInstruction_emits h).source (.generated rfl (by cases line.content <;> exact different "call" (by decide)))
      · cases h
    · split at h
      · cases h
      · exact appendInstruction_emits h
  · cases h; exact .same _

theorem appendStatement_expands (h : appendStatement resolve records p line = .ok q) : Expansion p q :=
  (appendStatement_emits h).toExpansion

end ViveProofs.CoreSyntax.Body
