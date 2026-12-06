-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Cursor

/-! Substituting the grammar for a parser inside a larger token range.
    The surrounding proof can use an induction hypothesis within that
    range. The result also accounts for all cursor movement. -/

namespace ViveProofs.Parser
open Vive.Surface

abbrev ReadRule (α : Type) := Cursor → α → Cursor → Prop

abbrev ExprRule := Nat → ReadRule Expr
abbrev ReadExpr : ExprRule := fun m => Reads (expression m)

def Framed (p : ReadRule α) := ∀ {s x t}, p s x t → Span s t

/-- A read occupies the segment from `s` to `t`. The proposed replacement
    applies when that segment falls between `lo` and `hi`. -/
structure Within (lo hi s t : Cursor) (replacement : Prop) : Prop where
  span : Span s t
  useAt : Span lo s → Span t hi → replacement

def Lifts (p q : ReadRule α) (lo hi : Cursor) : Prop :=
  ∀ {s x t}, p s x t → Within lo hi s t (q s x t)

namespace Within

theorem get (h : Within s t s t p) : p := h.useAt .refl .refl

theorem known (span : Span s t) (h : p) : Within lo hi s t p := ⟨span, fun _ _ => h⟩

theorem map (h : Within lo hi s t p) (f : p → q) : Within lo hi s t q :=
  ⟨h.span, fun a b => f (h.useAt a b)⟩

theorem seq (h : Within lo hi s t p) (k : Within lo hi t u q) (f : p → q → r) : Within lo hi s u r :=
  ⟨h.span.trans k.span, fun a b => f (h.useAt a (k.span.trans b)) (k.useAt (a.trans h.span) b)⟩

theorem before (h : Within lo hi t u p) (span : Span s t) : Within lo hi s u p :=
  ⟨span.trans h.span, fun a b => h.useAt (a.trans span) b⟩

theorem after (h : Within lo hi s t p) (span : Span t u) : Within lo hi s u p :=
  ⟨h.span.trans span, fun a b => h.useAt a (span.trans b)⟩

/-- A leading token puts the child strictly inside the parent. -/
theorem lead (h : Within (advance lo) hi (advance s) t p) : Within lo hi s t p :=
  ⟨Span.advance.trans h.span, fun a b => h.useAt ⟨a.same, Nat.succ_le_succ a.forward⟩ b⟩

end Within

namespace Lifts

theorem id (f : Framed p) : Lifts p p lo hi := fun h => .known (f h) h

theorem everywhere (f : Framed p) (imp : ∀ {s x t}, p s x t → q s x t) : Lifts p q lo hi :=
  fun h => .known (f h) (imp h)

theorem later (f : Lifts p q lo hi) : Lifts p q (advance lo) hi := fun v =>
  ⟨(f v).span, fun before after => (f v).useAt (Span.advance.trans before) after⟩

theorem steps {p q : α → ReadRule (ForInStep α)} (f : ∀ a, Lifts (p a) (q a) lo hi) :
    Lifts (Steps p first) (Steps q first) lo hi := by
  intro s x t h
  induction h with
  | done h => exact (f _ h).map Steps.done
  | more h _ ih => exact (f _ h).seq ih Steps.more

end Lifts

end ViveProofs.Parser
