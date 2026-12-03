-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Capabilities.Traversal

/-! A declarative assignment contains every pending grant and every
    state already visited. The production check returns the least such
    assignment, agreeing pointwise with typed authority inference. -/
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

private theorem send (valid : Protocols p q ideal (.ofList names)) (le : Partial seen ideal)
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

private theorem becomes (valid : Protocols p q ideal (.ofList names)) (le : Partial seen ideal)
    (pending : Covers q ideal (x :: rest)) :
    ∃ xs next, visit p names q x rest seen = .ok (xs,next) ∧ Partial next ideal ∧ Covers q ideal xs := by
  have arrive := pending x List.mem_cons_self
  obtain ⟨es,emits,ok⟩ := send valid le arrive
  exact ⟨_,_,visit_iff.mpr ⟨es,emits,rfl,rfl⟩,stored le arrive,
    List.forall_mem_append.mpr ⟨ok,fun y m => pending y (List.mem_cons_of_mem _ m)⟩⟩

theorem within (valid : Protocols p q ideal (.ofList names)) (run : Run (visit p names q) pending seen hist result)
    (le : Partial seen ideal) (requests : Covers q ideal pending) : ∃ out, result = .ok out ∧ Partial out ideal := by
  induction run with
  | empty => exact ⟨_,rfl,le⟩
  | failed h => obtain ⟨_,_,e,_⟩ := becomes valid le requests; rw [e] at h; contradiction
  | step h _ ih =>
    obtain ⟨_,_,e,in_,ok⟩ := becomes valid le requests
    cases Except.ok.inj (h.symm.trans e)
    exact ih in_ ok

theorem feasible (valid : Protocols p q ideal (.ofList names)) (run : Run (visit p names q) (entry q) {} hist result) :
    ∃ out, result = .ok out ∧ Partial out ideal :=
  within valid run (by simp [Partial]) (start valid)

theorem principal (done : states p names q = .ok held) : Typing.Authority.Principal p q (.ofList names) held := by
  intro ideal valid
  obtain ⟨_,_,run⟩ := states_iff.mp done
  obtain ⟨_,eq,le⟩ := feasible valid run
  cases Except.ok.inj eq
  exact ⟨states_protocols done,le⟩

theorem inferred (done : states p names q = .ok held) (i : Nat) :
    held[i]? = (Typing.Authority.infer p q (.ofList names)).val[i]? := by
  let best := Typing.Authority.infer p q (.ofList names)
  obtain ⟨fits,within_⟩ := best.property held (states_protocols done)
  have lower := (principal done _ fits).2
  cases h : held[i]? with
  | some value => exact (lower _ _ h).symm
  | none =>
    cases e : best.val[i]? with
    | none => rfl
    | some value => have := within_ _ _ e; rw [h] at this; contradiction

end Vive.Core.Capabilities
