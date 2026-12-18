-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total.Pass

/-! Progress of delimiter-controlled loops. A consumed delimiter
    before the terminal marker makes the remaining input shorter.
    The parser may stop without consuming the next delimiter. -/
namespace ViveProofs.Parser.Total
open Vive.Surface
open scoped Pass.Recursion

namespace Shortens

theorem bind (p : Parse α) (q : α → Parse (ForInStep β)) (before : Advances p)
    (short : ∀ a, Shortens (q a)) : Shortens (p >>= q) := by
  intro s a t term h
  obtain ⟨x,u,read,step⟩ := (reads_bind ..).mp h
  have move := before _ _ _ read
  exact Nat.lt_of_lt_of_le (short x u a t (term.next move) step) move.available

theorem accept (word) (q : Bool → Parse (ForInStep β)) (live : word ≠ "<eof>")
    (yes : Advances (q true)) (no : Shortens (q false)) : Shortens (Vive.Surface.accept word >>= q) := by
  intro s a t term h
  rcases (accept_bind q).mp h with ⟨kw,read⟩ | ⟨_,read⟩
  · exact term.smaller (by rwa [kw]) (yes _ _ _ read)
  · exact no _ _ _ term read

theorem expect (word) (q : Unit → Parse (ForInStep β)) (live : word ≠ "<eof>")
    (next_ : ∀ u, Advances (q u)) : Shortens (Vive.Surface.expect word >>= q) := by
  intro s a t term h
  obtain ⟨_,_,first,step⟩ := (reads_bind ..).mp h
  obtain ⟨kw,rfl⟩ := reads_expect.mp first
  exact term.smaller (by rwa [kw]) (next_ _ _ _ _ step)

theorem done (x : β) : Shortens (pure (.done x)) := by
  intro s a t _ h
  cases h

theorem cond [Decidable b] (p q : Parse (ForInStep β)) (hp : Shortens p) (hq : Shortens q) :
    Shortens (if b then p else q) := by split <;> assumption

theorem error (t : Token) (code msg : String) : Shortens (parseError t code msg : Parse (ForInStep β)) :=
  fun _ _ _ _ h => (reads_error h).elim

theorem syntaxError (t : Token) (msg : String) : Shortens (Vive.Surface.syntaxError t msg : Parse (ForInStep β)) :=
  error t _ msg

end Shortens

theorem After.repeatedEnd (step : Unit → β → Parse (ForInStep β)) (x) (each : ∀ a, After base (step () a))
    (short : ∀ a, Shortens (step () a)) (term : EndMarker base.tokens) :
    After base (forIn Lean.Loop.mk x step) := After.loop _ x each short term

theorem After.repeated (step : Unit → β → Parse (ForInStep β)) (x) (each : ∀ a, After base (step () a))
    (short : ∀ a, Shortens (step () a)) (term : Terminal base.tokens) :
    After base (forIn Lean.Loop.mk x step) := After.repeatedEnd _ x each short term.last

scoped macro "resolve" extra:term,* : tactic =>
  `(tactic| preserves After.expect, After.takeKeyword, After.expectKeyword, Consumes.takeKeyword, Consumes.expectKeyword, After.identifier, After.declaredName, After.number, After.repeated,
    Shortens.bind, Shortens.accept, Shortens.expect, Shortens.done, Shortens.cond,
    Shortens.error, Shortens.syntaxError, Advances.bind, Advances.cond, Advances.loop, Advances.pure,
    Advances.lift, Advances.get, Advances.peek, Advances.peekAt, Advances.take, Advances.takeKeyword, Advances.expectKeyword, Advances.accept, Advances.expect,
    Advances.identifier, Advances.declaredName, Advances.error, Advances.syntaxError, Advances.discard, advances_number,
    advances_application, forward.expression, Bool.false_eq_true, Bool.not_false, Bool.not_true, String.reduceEq, ne_eq, not_false_eq_true,
    $[$extra:term],*)

theorem After.referenceFields (term : EndMarker base.tokens) (n : String) : After base (Vive.Surface.referenceFields n) := by
  unfold Vive.Surface.referenceFields Vive.Surface.dottedFields
  resolve After.repeatedEnd

theorem After.reference (term : EndMarker base.tokens) : After base Vive.Surface.reference := by
  unfold Vive.Surface.reference Vive.Surface.dottedFields Vive.Surface.Parser.memberName
  resolve After.repeatedEnd

theorem After.application (root : Token) : After base (Vive.Surface.Parser.applicationName root) := by
  intro s before
  unfold Preserves
  rw [Applications.application_step]
  cases hit : Vive.Surface.Parser.applicationEnd s.tokens s.pos root (token s) with
  | none =>
    dsimp only
    cases Applications.plainName root s with
    | ok _ => exact .refl
    | error e => exact After.syntaxError e.token e.message s before
  | some stop =>
    dsimp only
    cases gap : Vive.Surface.Parser.splitWord? s.tokens s.pos stop with
    | none =>
      dsimp only
      cases bound : Applications.suffixAt s stop with
      | ok _ =>
        exact (Applications.Applied.typed (Applications.find_iff.mp hit) ((splitWord_iff ..).mp gap) bound).span
      | error e => exact After.syntaxError e.token e.message s before
    | some t => exact After.syntaxError t _ s before

theorem leading (q : Unit → Parse α) (next_ : ∀ x, After (advance base) (q x)) :
    After base (discard take >>= q) :=
  After.consumed _ _ (After.discard _ After.take) (Consumes.discard _ Consumes.take) next_

theorem leadingKeyword (q : Unit → Parse α) (next_ : ∀ x, After (advance base) (q x)) :
    After base (takeKeyword >>= q) :=
  After.consumed _ _ After.takeKeyword Consumes.takeKeyword next_

theorem namedStart (q : Token → Parse α) (next_ : ∀ x, After (advance base) (q x)) :
    After base (identifier >>= q) :=
  After.consumed _ _ After.identifier Consumes.identifier next_

structure Readers (base : Cursor) : Prop where
  value : ∀ m, 0 < m → After base (expression m)

end ViveProofs.Parser.Total
