-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Table

/-! Each complete pure table yields either unconditional strong
    normalization or a declared input that diverges. Arguments
    outside the declared domain take the entry refusal path. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Replay
variable {p : Borrowed.Program}

private theorem refuses {env : Activation} (h : parameters proc.params ws = none) :
    Route send (SmallStep.invoke env proc ws) (.done none) := by
  let b := (control Activation).block proc.body
  have go : arguments proc ws = .inr (.answer none) := by simp [arguments,h]
  change Finite send (.seq (.seq (.done (arguments proc ws)) (Sum.elim (b.code env) (fun x => .done (.inr x)))) SmallStep.publish) () none ()
  rw [go]
  exact .cons (.enter .resume) (.cons .resume .refl)

def isInput (p : Borrowed.Program) (name : String) (xs : Borrowed.Actuals) :=
  ∃ d, p name = some d ∧ (d.decl.params.read xs).isSome ∧ d.decl.accepts xs

theorem Table.valid (t : Table p k) (seen : (ws,out) ∈ t.cases_) : isInput p k (inputs ws) :=
  ⟨t.decl,t.selected,t.declared seen⟩

theorem Table.lookup (t : Table p k) (declared : isInput p k args) :
    ∃ ws ans, args = inputs ws ∧ (ws,ans) ∈ t.cases_ := by
  obtain ⟨_,found,read,declared⟩ := declared
  cases Option.some.inj (t.selected.symm.trans found)
  exact t.available declared read

theorem Table.complete (t : Table p k) (valid : ∀ pair ∈ t.cases_, pair.snd ≠ .infinite) :
    Settled p k := by
  intro grant ch args
  change Ends (sender p grant ch) _ (start p k args)
  cases read : t.decl.decl.params.read args
  · simp only [start,t.selected,read]
    exact Ends.blocked
  rename_i result
  obtain ⟨ws,r⟩ := result
  by_cases h : t.decl.decl.accepts args
  · obtain ⟨words,ans,rfl,hit⟩ := t.available h (by simp [read])
    have out := t.sound _ hit
    cases ans with
    | infinite => exact (valid _ hit rfl).elim
    | result v => exact (normal (isolates p grant ch) out).weaken (by intros; trivial)
  · have no : parameters t.decl.decl.body.params ws = none := by
      rw [Borrowed.Declaration.bound_iff,(Borrowed.Formals.given read).packet] at h
      simpa using h
    simp only [start,t.selected,read]
    exact (normal (isolates p grant ch) (refuses no)).weaken (by intros; trivial)

structure Witness (p : Borrowed.Program) (key : String) where
  args : Packet
  fits : isInput p key (inputs args)
  loop_ : Is (direct p) (start p key (inputs args)) .infinite

theorem Witness.diverges (w : Witness p key) (ch : Borrowed.Channel) {s : ch.carrier} :
    Diverges ((p.scheduled grant).on ch) key (inputs w.args) s :=
  endless (isolates p grant ch) w.loop_

theorem Witness.refuted (w : Witness p key) : ¬Settled p key :=
  fun h => h.no_infinite (w.diverges (grant := p.grant) (s := {}) .closed)

def Table.assess (t : Table p k) : (PLift (Settled p k)) ⊕ Witness p k :=
  match h : t.cases_.find? (fun x => decide (x.snd = .infinite)) with
  | none => .inl ⟨t.complete (by simpa using List.find?_eq_none.mp h)⟩
  | some pair =>
    have seen := List.mem_of_find?_eq_some h
    have eq : pair.snd = Answer.infinite := of_decide_eq_true (List.find?_some (p := fun x : Item => decide (x.snd = .infinite)) h)
    .inr ⟨pair.fst,t.valid seen,by rw [←eq]; exact t.sound _ seen⟩

end Replay

end Termination

end Vive.Compiler.Correspondence.Lexical
