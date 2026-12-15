-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Capabilities.Traversal

/-! A declarative assignment contains every pending grant and every
    state already visited. The production check returns the least such
    assignment whenever one exists. -/
namespace Vive.Core.Typing.Authority

def Principal (p : Checked) (q : CheckedProc) (faults : Std.HashSet String) (held : Grants) :=
  ∀ other, Protocols p q other faults → Protocols p q held faults ∧ Capabilities.Partial held other

end Vive.Core.Typing.Authority

namespace Vive.Core.Capabilities

open Analysis.Worklist (Run)
open Typing (Arrives Protocols Authorized)

theorem start (valid : Protocols p q ideal faults) : Covers q ideal (entry q) := by
  unfold entry
  split
  · simp [Covers]
  rename_i nonempty
  have hi : q.code.size > 0 := Array.size_pos_iff.mpr (by simpa [Array.isEmpty] using nonempty)
  simpa [Covers] using valid.2.1 hi

private theorem send (valid : Protocols p q ideal names) (le : Partial seen ideal)
    (arrive : Arrives q ideal x.1 x.2) :
    ∃ es, Emitted p names q seen x es ∧ Covers q ideal es := by
  obtain ⟨bound,held⟩ := arrives_iff.mp arrive
  cases old : seen[x.1]? with
  | some g =>
    have same := (le _ _ old).symm.trans held
    exact ⟨[],.inl ⟨old.trans same,rfl⟩,by simp [Covers]⟩
  | none =>
    obtain ⟨ins,read_,rule⟩ := valid.2.2 x.1 (List.mem_range.mpr bound) x.2 (by simp [held])
    have lookup : q.code[x.1]! = ins := by
      rw [getElem!_pos q.code x.1 bound]
      exact (Array.getElem?_eq_some_iff.mp read_).2
    rw [←lookup] at rule
    obtain ⟨es,ok,cover⟩ := expansion_iff.mpr rule
    exact ⟨es,.inr ⟨old,ok⟩,cover⟩

private theorem stored (le : Partial seen ideal) (head : Arrives q ideal pc g) :
    Partial (seen.insert pc g) ideal := by
  intro i u h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i eq
    cases eq_of_beq eq
    exact (arrives_iff.mp head).2.trans h
  · exact le i u h

private def unseen (q : CheckedProc) (seen : Table) :=
  (List.range q.code.size).filter (!seen.contains ·)

/-- A valid assignment covers every pending arrival, even when an edge
    returns to a checked instruction. Only a fresh PC sends successors. -/
theorem solve (valid : Protocols p q ideal names) (seen : Table) (pending : List Claim)
    (le : Partial seen ideal) (requests : Covers q ideal pending) :
    ∃ hist out, Run (visit p names q) pending seen hist (.ok out) ∧ Partial out ideal :=
  match pending with
  | [] => ⟨[],seen,.empty,le⟩
  | x :: rest => by
    have arrive := requests x List.mem_cons_self
    obtain ⟨es,emits,ok⟩ := send valid le arrive
    have todo := List.forall_mem_append.mpr ⟨ok,fun y m => requests y (List.mem_cons_of_mem _ m)⟩
    obtain ⟨_,out,run,sub⟩ := solve valid (seen.insert x.1 x.2) (es ++ rest) (stored le arrive) todo
    exact ⟨_,out,.step (visit_iff.mpr ⟨es,emits,rfl,rfl⟩) run,sub⟩
termination_by ((unseen q seen).length,pending.length)
decreasing_by
  let keep := fun i => !(x.1 == i)
  have after : unseen q (seen.insert x.1 x.2) = (unseen q seen).filter keep := by
    simp [unseen,keep,List.filter_filter,Std.HashMap.contains_insert,Bool.not_or]
  rw [after]
  rcases emits with ⟨hit,rfl⟩ | ⟨absent,ok⟩
  · have missing : x.1 ∉ unseen q seen := by simp [unseen,Std.HashMap.contains_eq_isSome_getElem?,hit]
    rw [List.filter_eq_self.mpr (fun _ h => by simp [keep]; rintro rfl; exact missing h)]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    rw [List.length_filter_lt_length_iff_exists]
    exact ⟨x.1,by simp [unseen,expanded_pc ok,Std.HashMap.contains_eq_isSome_getElem?,absent],by simp [keep]⟩

/-- Every declaratively authorized worker passes the executable grant check. -/
theorem complete (valid : Protocols p q ideal names) :
    ∃ held, states p names q = .ok held ∧ Partial held ideal := by
  obtain ⟨_,held,run,sub⟩ := solve valid {} (entry q) (by simp [Partial]) (start valid)
  exact ⟨held,states_iff.mpr ⟨valid.1,_,run⟩,sub⟩

theorem principal (done : states p names q = .ok held) : Typing.Authority.Principal p q names held := by
  intro ideal valid
  obtain ⟨_,same,sub⟩ := complete valid
  cases Except.ok.inj (same.symm.trans done)
  exact ⟨states_protocols done,sub⟩

theorem accepted_iff : (∃ held, states p names q = .ok held) ↔ ∃ ideal, Typing.Protocols p q ideal names := by
  constructor
  · rintro ⟨held,done⟩
    exact ⟨held,states_protocols done⟩
  rintro ⟨ideal,valid⟩
  obtain ⟨held,run,_⟩ := complete valid
  exact ⟨held,run⟩

end Vive.Core.Capabilities
