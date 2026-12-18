-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Progress
import ViveProofs.Parser.Terminal

/-! State preservation for all outcomes of a recursive read. The
    bottom of the flat order used by the parser has an empty token
    array. Preserving a terminated input therefore proves that the
    read has a defined result for successful and malformed sources. -/
namespace ViveProofs.Parser.Total
open Vive.Surface Lean.Order
open scoped Pass.Recursion

def Code (code : String) := code ∈ ["S_SYNTAX","S_UNSUPPORTED","S_SCOPE"]

def Diagnostic (path msg : String) :=
  ∃ site code detail, Code code ∧ failAt path site code detail = (.error msg : Except String Unit)

/-- The diagnostic names the path of the failure cursor and its
    payload is emitted by the common located diagnostic constructor. -/
def Outcome (start : Cursor) : EStateM.Result String Cursor α → Prop
  | .ok _ s => Span start s
  | .error msg s => Span start s ∧ Diagnostic s.path msg

theorem Outcome.prepend (span : Span s t) (h : Outcome t result) : Outcome s result := by
  cases result with
  | ok x u => exact span.trans h
  | error msg u => exact ⟨span.trans h.1,h.2⟩

def Preserves (p : Parse α) (s : Cursor) := Outcome s (p s)

theorem Preserves.diagnostic (good : Preserves p s) (read : p s = .error msg u) :
    Span s u ∧ Diagnostic s.path msg := by
  unfold Preserves at good
  rw [read] at good
  exact ⟨good.1,good.1.path ▸ good.2⟩

theorem Preserves.span (ok : Preserves p s) (read : Reads p s x t) : Span s t := by
  unfold Preserves at ok
  rw [read] at ok
  exact ok

theorem bottom : (⊥ : EStateM.Result String Cursor α) = .error "" default := by
  have low := bot_le (EStateM.Result.error "" default : EStateM.Result String Cursor α)
  change FlatOrder.rel (b := EStateM.Result.error "" default) (⊥ : EStateM.Result String Cursor α) _ at low
  generalize (⊥ : EStateM.Result String Cursor α) = x at low ⊢
  cases low <;> rfl

/-- With a terminal marker in the input, preserving the token array
    rules out the undefined value of the recursive reader. -/
theorem Preserves.defined (ok : Preserves p s) (input : Terminal s.tokens) : p s ≠ ⊥ := by
  rw [bottom]
  intro bad
  unfold Preserves at ok
  rw [bad] at ok
  have empty : #[] = s.tokens := ok.1.tokens
  have last := input.last
  rw [←empty] at last
  cases last

theorem Preserves.bind {p : Parse α} {q : α → Parse β} (first : Preserves p s)
    (next : ∀ a t, Reads p s a t → Preserves (q a) t) : Preserves (p >>= q) s := by
  unfold Preserves at *
  simp only [Bind.bind,EStateM.bind]
  cases read : p s with
  | error e t => rw [read] at first; exact first
  | ok a t => rw [read] at first; exact Outcome.prepend first (next a t read)

/-- Each read beginning at or after the base cursor preserves the
    input context, even on a diagnostic. -/
def After (base : Cursor) (p : Parse α) := ∀ s, Span base s → Preserves p s

/-- Looping again requires a strictly smaller remaining input. -/
def Shortens (p : Parse (ForInStep α)) :=
  ∀ s a t, EndMarker s.tokens → Reads p s (.yield a) t → remaining t < remaining s

namespace After

theorem start (h : After s p) : Preserves p s := h s .refl

theorem later (h : After first p) (span : Span first later_) : After later_ p :=
  fun s before => h s (span.trans before)

theorem advance (h : After first p) : After (Parser.advance first) p := h.later .advance

theorem bind (p : Parse α) (q : α → Parse β) (a : After base p) (b : ∀ x, After base (q x)) :
    After base (p >>= q) := fun s before =>
  (a s before).bind (fun x t read => b x t (before.trans ((a s before).span read)))

theorem consumed (p : Parse α) (q : α → Parse β) (a : After base p) (eat : Consumes p)
    (b : ∀ x, After (Parser.advance base) (q x)) : After base (p >>= q) := by
  intro s before
  have next : Span (Parser.advance base) (Parser.advance s) := ⟨before.same,Nat.succ_le_succ before.forward⟩
  exact (a s before).bind (fun x t h => b x t (next.trans (eat _ _ _ h)))

theorem cond [Decidable b] (p q : Parse α) (left : After base p) (right : After base q) :
    After base (if b then p else q) := by split <;> assumption

theorem pure (x : α) : After base (pure x) := fun _ _ => .refl

theorem discard (p : Parse α) (h : After base p) : After base (discard p) := bind _ _ h (fun _ => pure ())

theorem failure (site : Site) (code msg : String) (known : Code code) :
    After base (do liftM <| failAt (← get).path site code msg : Parse α) :=
  fun _ _ => ⟨.refl,site,code,msg,known,rfl⟩

theorem failure_bind (site : Site) (code msg : String) (known : Code code) (q : Unit → Parse α) :
    After base (do
      let s ← get
      let y ← liftM (failAt s.path site code msg)
      q y) := fun _ _ => ⟨.refl,site,code,msg,known,rfl⟩

theorem get : After base (get : Parse Cursor) := fun _ _ => .refl

theorem modify (f : Cursor → Cursor) (move : Advances (modify f)) : After base (modify f) :=
  fun s _ => move s () (f s) rfl

theorem peek : After base peek := by
  intro s _
  unfold Preserves; rw [peek_eq]; exact .refl

theorem peekAt (n) : After base (peekAt n) := by
  intro s _
  unfold Preserves; rw [peekAt_eq]; exact .refl

theorem take : After base take := by
  intro s _
  unfold Preserves; rw [take_eq]; exact .advance

theorem accept (word) : After base (accept word) := by
  intro s _
  unfold Preserves
  rw [accept_eq]
  split
  · exact .advance
  · exact .refl

theorem error (tok : Token) (code msg : String) (known : Code code) :
    After base (parseError tok code msg : Parse α) :=
  failure tok.toSite code msg known

theorem syntaxError (tok : Token) (msg : String) : After base (Vive.Surface.syntaxError tok msg : Parse α) :=
  error tok _ msg (by unfold Code; simp)

private theorem run {step : β → Parse (ForInStep β)} (each : ∀ x, After base (step x))
    (less : ∀ x, Shortens (step x)) (term : EndMarker base.tokens) (before : Span base s) (x) :
    Preserves (Pass.Recursion.loop step x) s := by
  rw [Pass.Recursion.loop]
  have ok := each x s before
  apply ok.bind
  intro y t h
  cases y with
  | done _ => exact .refl
  | yield v =>
    have smaller := less x s v t (term.next before) h
    exact run each less term (before.trans (ok.span h)) v
termination_by remaining s

theorem loop (step : β → Parse (ForInStep β)) (x) (each : ∀ x, After base (step x))
    (less : ∀ x, Shortens (step x)) (term : EndMarker base.tokens) : After base (Pass.Recursion.loop step x) :=
  fun _ before => run each less term before x

end After

scoped macro "preserves" extra:term,* : tactic =>
  `(tactic| simp (config := { maxDischargeDepth := 64 }) only
    [*, ↓reduceIte, After.bind, After.cond, After.pure, After.failure, After.failure_bind, After.modify, After.get,
      After.peek, After.peekAt, After.take, After.accept, After.error, Code, List.mem_cons_self, List.mem_cons, or_true, true_or, After.syntaxError, After.discard,
      Consumes.discard, Consumes.take, Consumes.expect, Consumes.identifier, implies_true, $[$extra:term],*])

theorem After.expect (word) : After base (Vive.Surface.expect word) := by
  unfold Vive.Surface.expect
  preserves

theorem After.requireLexical (t) : After base (Vive.Surface.requireLexical t) := by
  unfold Vive.Surface.requireLexical
  preserves

theorem After.takeKeyword : After base Vive.Surface.takeKeyword := by
  unfold Vive.Surface.takeKeyword
  preserves After.requireLexical

theorem After.expectKeyword (word) : After base (Vive.Surface.expectKeyword word) := by
  unfold Vive.Surface.expectKeyword
  preserves After.expect, After.requireLexical

theorem After.identifier : After base Vive.Surface.identifier := by
  unfold Vive.Surface.identifier readName
  preserves

theorem After.declaredName : After base Vive.Surface.declaredName := by
  unfold Vive.Surface.declaredName readName
  preserves

theorem After.number (tok) : After base (Vive.Surface.number tok) := by
  unfold Vive.Surface.number
  dsimp only
  split <;> preserves

end ViveProofs.Parser.Total
