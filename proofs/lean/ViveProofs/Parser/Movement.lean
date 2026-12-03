-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Cursor

/-! Source tokens, scope and mode survive every successful read by the
    mutually recursive expression, statement and block parsers. -/

namespace ViveProofs.Parser
open Vive.Surface
open scoped Pass.Recursion

variable {α β : Type}

def Advances (p : Parse α) : Prop :=
  Sound (fun s _ t => Span s t) p

namespace Advances

theorem pure (a : α) : Advances (pure a) := by
  intro s v t h
  obtain ⟨_, rfl⟩ := (reads_pure a).mp h
  exact .refl

theorem bind (p : Parse α) (q : α → Parse β)
    (hp : Advances p) (hq : ∀ a, Advances (q a)) : Advances (p >>= q) := by
  intro s b t h
  obtain ⟨a, u, first, second⟩ := (reads_bind ..).mp h
  exact (hp _ _ _ first).trans (hq _ _ _ _ second)

theorem discard (p : Parse α) (hp : Advances p) : Advances (discard p) := by
  intro s v t h
  obtain ⟨a, read⟩ := (reads_discard p).mp h
  exact hp _ _ _ read

theorem loop (x : β) (f : Unit → β → Parse (ForInStep β))
    (h : ∀ i b, Advances (f i b)) : Advances (forIn Lean.Loop.mk x f) := by
  intro s a t ran
  have walk := (forIn_iff f).mp ran
  clear ran
  induction walk with
  | done stop => exact h _ _ _ _ _ stop
  | more step _ ih => exact (h _ _ _ _ _ step).trans ih

theorem get : Advances (get : Parse Cursor) := by
  intro s a t h
  obtain ⟨_, rfl⟩ := reads_get.mp h
  exact .refl

theorem peek : Advances peek := by
  intro s a t h
  obtain ⟨_, rfl⟩ := reads_peek.mp h
  exact .refl

theorem peekAt (n : Nat) : Advances (peekAt n) := by
  intro s a t h
  obtain ⟨_, rfl⟩ := reads_peekAt.mp h
  exact .refl

theorem take : Advances take := by
  intro s a t h
  obtain ⟨_, rfl⟩ := reads_take.mp h
  exact .advance

theorem accept (word : String) : Advances (accept word) := by
  intro s a t h
  cases a
  · obtain ⟨_, rfl⟩ := reads_accept_no.mp h
    exact .refl
  · obtain ⟨_, rfl⟩ := reads_accept_yes.mp h
    exact .advance

theorem expect (word : String) : Advances (expect word) := by
  intro s a t h
  obtain ⟨_, rfl⟩ := reads_expect.mp h
  exact .advance

theorem identifier : Advances identifier := by
  intro s a t h
  obtain ⟨_, _, rfl⟩ := reads_identifier.mp h
  exact .advance

theorem error (t : Token) (code msg : String) : Advances (parseError t code msg : Parse α) :=
  fun _ _ _ h => (reads_error h).elim

theorem syntaxError (t : Token) (msg : String) : Advances (syntaxError t msg : Parse α) :=
  error t _ msg

theorem lift (p : Except String α) : Advances (liftM p) := by
  cases p with
  | error e => intro _ _ _ h; cases h
  | ok a => exact pure a

theorem modify (f : Cursor → Cursor) (hf : ∀ s, Span s (f s)) : Advances (modify f) := by
  intro s v t h
  cases (reads_modify f).mp h
  exact hf s

theorem cond [Decidable b] (p q : Parse α) (hp : Advances p) (hq : Advances q) :
    Advances (if b then p else q) := by
  split <;> assumption

end Advances

scoped macro "cursor_motion" extra:term,* : tactic =>
  `(tactic| simp (config := { maxDischargeDepth := 64 }) only
    [*, Advances.bind, Advances.cond, Advances.loop, Advances.pure, Advances.lift, Advances.get,
      Advances.peek, Advances.peekAt, Advances.take, Advances.accept, Advances.expect, Advances.identifier,
      Advances.error, Advances.syntaxError, Advances.discard, implies_true, $[$extra:term],*])

theorem advances_number (t : Token) : Advances (number t) := by
  unfold number
  dsimp only
  split <;> cursor_motion

theorem advances_reference : Advances reference := by
  unfold reference
  cursor_motion

theorem advances_close (opening : Token) : Advances (Vive.Surface.Parser.closeBlock opening) := by
  unfold Vive.Surface.Parser.closeBlock
  cursor_motion

theorem advances_payloads : Advances Vive.Surface.Parser.patternPayloads := by
  unfold Vive.Surface.Parser.patternPayloads
  cursor_motion

private abbrev AngleState := MProd (Option Token) (MProd Nat (MProd (Array String) Nat))

theorem advances_application (root : Token) : Advances (Vive.Surface.Parser.applicationName root) := by
  intro s a t h
  unfold Vive.Surface.Parser.applicationName at h
  simp only [pure_bind, reads_bind, reads_get, reads_peek, and_assoc, exists_and_left, exists_eq_left'] at h
  split at h
  · obtain ⟨_, rfl⟩ := (reads_pure _).mp h
    exact .refl
  · obtain ⟨b, u, run, finish⟩ := (reads_bind ..).mp h
    have trace := (forIn_iff _).mp run
    let P := fun (b : AngleState) u => Span s u ∧ s.pos ≤ b.snd.snd.snd
    have both : P b u := by
      apply trace.invariant P ⟨.refl, Nat.le_refl _⟩
      intro state v y z cond read
      clear run h trace finish
      repeat' split at read
      all_goals
        cases read
        exact ⟨by first | exact cond.1 | exact ⟨rfl, Nat.le_succ_of_le cond.2⟩,
          by first | exact cond.2 | exact Nat.le_succ_of_le cond.2⟩
    rcases b with ⟨cached,depth,words,pos⟩
    cases cached <;> obtain ⟨_,rfl⟩ := (reads_pure _).mp finish <;> exact both.1

theorem advances_typeRef : Advances typeRef := by
  unfold typeRef
  cursor_motion advances_reference

end ViveProofs.Parser
