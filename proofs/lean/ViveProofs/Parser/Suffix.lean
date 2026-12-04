-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Infix
import ViveProofs.Parser.Region

/-! Postfix operators in the value parser. Field selectors and indices
    compose from left to right. A window ends that sequence. A stream
    of question marks then propagates the accumulated expression. -/
namespace ViveProofs.Parser

open Vive.Surface
open Pass.Recursion (loop)
open scoped Pass.Recursion

abbrev ExprRule := Nat → ReadRule Expr
abbrev ReadExpr : ExprRule := fun m => Reads (expression m)

/-- The data of a single selector, including the original location of
    its field name or opening bracket. -/
inductive Selector (logical : Bool) (child : ExprRule) (base : Expr) (s : Cursor) : ForInStep Expr → Cursor → Prop
  | stop (boundary : (token s).text ≠ "." ∧ (token s).text ≠ "[") :
      Selector logical child base s (.done base) s
  | field (dot : (token s).text = ".")
      (name : Named (advance s) (token (advance s)).text) :
      Selector logical child base s (.yield (.field base (token (advance s)))) (advance (advance s))
  | index (bracket : (token s).text = "[")
      (value : child 1 (advance s) ix u) (close : (token u).text = "]") :
      Selector logical child base s (.yield (.index base (token s).toSite ix)) (advance u)
  | window (bracket : (token s).text = "[")
      (first : child 1 (advance s) lo u) (sep : (token u).text = if logical then "," else "..")
      (last : child 1 (advance u) hi v) (close : (token v).text = "]") :
      Selector logical child base s (.done (.window base (token s).toSite lo hi)) (advance v)

inductive Question (base : Expr) (s : Cursor) : ForInStep Expr → Cursor → Prop
  | stop (boundary : (token s).text ≠ "?") : Question base s (.done base) s
  | add (op : (token s).text = "?") : Question base s (.yield (.propagate (token s) base)) (advance s)

def Suffix (logical : Bool) (child : ExprRule) (base : Expr) (s : Cursor) (value : Expr) (t : Cursor) : Prop :=
  ∃ e u, Steps (Selector logical child) base s e u ∧ Steps Question e u value t

theorem Lifts.selector {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) (base) :
    Lifts (Selector logical child base) (Selector logical other base) lo hi := by
  intro s x t h
  cases h with
  | stop end_ => exact .known .refl (.stop end_)
  | field dot name => exact .known (Span.advance.trans .advance) (.field dot name)
  | index bracket value close =>
    exact (((f value).after .advance).lead).map fun v => .index bracket v close
  | window bracket a dots b close =>
    exact ((((f a).after .advance).seq ((f b).after .advance) fun a b => Selector.window bracket a dots b close).lead)

theorem Question.framed (base) : Framed (Question base) := by
  intro s x t h
  cases h with
  | stop _ => exact .refl
  | add _ => exact .advance

theorem Lifts.suffix {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) (base) :
    Lifts (Suffix logical child base) (Suffix logical other base) lo hi := by
  rintro s x t ⟨e,u,pick,mark⟩
  exact (steps f.selector pick).seq (steps (fun x => Lifts.id (p := Question x) (Question.framed x)) mark)
    fun p m => ⟨e,u,p,m⟩

private theorem loops (logical : Bool) :
    ∃ pick mark : Expr → Parse (ForInStep Expr),
      (∀ base, Vive.Surface.Parser.postfix logical base = (loop pick base >>= loop mark)) ∧
      (∀ base s e t, Reads (pick base) s e t ↔ Selector logical ReadExpr base s e t) ∧
      (∀ base s e t, Reads (mark base) s e t ↔ Question base s e t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · intro base
    rw [Vive.Surface.Parser.postfix]
    simp only [bind_pure, forIn_eq]
    exact rfl
  · intro base s e t
    simp only [accept_bind, reads_bind, reads_ite, reads_peek, reads_take, reads_discard, reads_identifier,
      reads_expect, reads_pure, pure_bind, and_assoc, exists_and_left, exists_eq_left']
    simp [and_assoc, exists_and_left]
    constructor
    · rintro (⟨dot, name, rfl, rfl⟩ | ⟨noDot, rest⟩)
      · exact .field dot name
      rcases rest with ⟨bracket, _, _, first, tail⟩ | ⟨end_, rfl, rfl⟩
      · rcases tail with ⟨_, close, rfl, rfl⟩ | ⟨dots, _, _, last, close, rfl, rfl⟩
        · exact .index bracket first close
        · exact .window bracket first dots last close
      · exact .stop ⟨noDot, end_⟩
    · intro h
      cases h with
      | stop stop => exact .inr ⟨stop.1, .inr ⟨stop.2, rfl, rfl⟩⟩
      | field dot name => exact .inl ⟨dot, name, rfl, rfl⟩
      | index bracket first close =>
        exact .inr ⟨by simp [bracket], .inl ⟨bracket, _, _, first, .inl ⟨by cases logical <;> simp [close], close, rfl, rfl⟩⟩⟩
      | window bracket first dots last close =>
        exact .inr ⟨by simp [bracket], .inl ⟨bracket, _, _, first, .inr ⟨dots, _, _, last, close, rfl, rfl⟩⟩⟩
  · intro base s e t
    simp only [reads_bind, reads_ite, reads_peek, reads_take, reads_pure, pure_bind,
      and_assoc, exists_and_left, exists_eq_left', beq_iff_eq]
    constructor
    · rintro (⟨mark,rfl,rfl⟩ | ⟨end_,rfl,rfl⟩)
      · exact .add mark
      · exact .stop end_
    · intro h
      cases h with
      | add mark => exact .inl ⟨mark, rfl, rfl⟩
      | stop end_ => exact .inr ⟨end_, rfl, rfl⟩

theorem postfix_iff : Reads (Vive.Surface.Parser.postfix logical base) s x t ↔ Suffix logical ReadExpr base s x t := by
  obtain ⟨pick, mark, eq, hp, hm⟩ := loops logical
  rw [eq, reads_bind]
  simp only [loop_iff, Steps.congr hp, Steps.congr hm, Suffix]

end ViveProofs.Parser
