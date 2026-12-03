-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Head
import ViveProofs.Text.Prefix

/-! Membership in the logical reader. The right operand can be a
    quoted token, a list of integer literals, or an interval with
    two expressions whose operators bind tighter than comparison. -/
namespace ViveProofs.Parser.Logical
open Vive.Surface
open Vive.Surface.Parser (membership)
open Grammar.Lexical (Integer)
open Pass.Recursion (loop)
open scoped Pass.Recursion

def IntegerAt (s : Cursor) (n : Nat) :=
  (token s).text.front.isDigit = true ∧ Integer (token s).text n

inductive Element (xs : Array Expr) (s : Cursor) : ForInStep (Array Expr) → Cursor → Prop
  | last (value : IntegerAt s n) (end_ : (token (advance s)).text = "]") :
      Element xs s (.done (xs.push (.literal (token s).toSite n))) (advance (advance s))
  | more (value : IntegerAt s n) (comma : (token (advance s)).text = ",") :
      Element xs s (.yield (xs.push (.literal (token s).toSite n))) (advance (advance s))

inductive Elements (lhs : Expr) (s : Cursor) : Array Expr → Cursor → Prop
  | empty (end_ : (token s).text = "]") : Elements lhs s #[lhs] (advance s)
  | items (start : (token s).text ≠ "]") (values : Steps Element #[lhs] s xs t) : Elements lhs s xs t

theorem Elements.span (h : Elements lhs s xs t) : Span s t := by
  cases h with
  | empty _ => exact .advance
  | items _ read =>
    have value (xs) : Lifts (Element xs) (Element xs) s t := by
      intro a x b h
      refine .known ?_ h
      cases h <;> exact Span.advance.trans .advance
    exact (Lifts.steps value read).span

inductive Membership (child : ExprRule) (op : Token) (lhs : Expr) (s : Cursor) : Expr → Cursor → Prop
  | bytes (quote : (token s).text.startsWith "\"") :
      Membership child op lhs s (.call {op with text := "in bytes"} #[lhs,.name (token s)]) (advance s)
  | list (bracket : (token s).text = "[") (values : Elements lhs (advance s) xs t) :
      Membership child op lhs s (.call {op with text := "in []"} xs) t
  | range (plain : (token s).text.startsWith "\"" = false) (bound : (token s).text ≠ "[")
      (low : child 5 s a u) (dots : (token u).text = "..") (high : child 5 (advance u) b t) :
      Membership child op lhs s (.call {op with text := "in .."} #[lhs,a,b]) t

theorem member_lifts {child other : ExprRule} (f : Lifts (child 5) (other 5) lo hi) (op lhs) :
    Lifts (Membership child op lhs) (Membership other op lhs) lo hi := by
  intro s x t read
  cases read with
  | bytes quote => exact .known .advance (.bytes quote)
  | list bracket vals => exact .known (Span.advance.trans vals.span) (.list bracket vals)
  | range plain bound a dots b =>
    exact ((f a).after .advance).seq (f b) fun x y => .range plain bound x dots y

private theorem run (op lhs) :
    ∃ step : Array Expr → Parse (ForInStep (Array Expr)),
      (membership op lhs = (do
        if (← peek).text.startsWith "\"" then
          return .call {op with text := "in bytes"} #[lhs,.name (← take)]
        if ← accept "[" then
          let mut args := #[lhs]
          unless ← accept "]" do args ← loop step args
          return .call {op with text := "in []"} args
        let low ← expression 5
        expect ".."
        let high ← expression 5
        return .call {op with text := "in .."} #[lhs,low,high])) ∧
      (∀ xs s out t, Reads (step xs) s out t ↔ Element xs s out t) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · rw [membership]
    simp only [forIn_eq,bind_pure]
    exact rfl
  · intro xs s out t
    simp only [reads_bind,reads_take,reads_ite,reads_pure,reads_syntaxError,integer_read,
      reads_expect,accept_bind,and_assoc,exists_and_left,exists_eq_left']
    simp [and_assoc,exists_and_left]
    constructor
    · rintro ⟨first,_,value,⟨_,comma,rfl,rfl⟩ | ⟨stop,rfl,rfl⟩⟩
      · exact .more ⟨first,value⟩ comma
      · exact .last ⟨first,value⟩ stop
    · intro h
      cases h with
      | more value comma => exact ⟨value.1,_,value.2,.inl ⟨by simp [comma],comma,rfl,rfl⟩⟩
      | last value close => exact ⟨value.1,_,value.2,.inr ⟨close,rfl,rfl⟩⟩

private theorem unquoted : "[".startsWith "\"" = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨rest,eq⟩ := (Text.startsWith_iff _ _).mp h
  change ['['] = '"' :: rest at eq
  cases eq

theorem membership_iff : Reads (membership op lhs) s e t ↔ Membership ReadExpr op lhs s e t := by
  obtain ⟨step,eq,rule⟩ := run op lhs
  rw [eq]
  simp only [reads_bind,reads_peek,reads_take,reads_ite,reads_expect,reads_pure,accept_bind,
    and_assoc,exists_and_left,exists_eq_left',loop_iff,Steps.congr rule]
  simp [and_assoc,exists_and_left]
  constructor
  · rintro (⟨quote,rfl,rfl⟩ | ⟨plain,rest⟩)
    · exact .bytes quote
    rcases rest with ⟨start,_,_,lo,dots,_,hi,rfl⟩ | ⟨bracket,rest⟩
    · exact .range plain start lo dots hi
    rcases rest with ⟨start,_,items,rfl⟩ | ⟨stop,rfl,rfl⟩
    · exact .list bracket (.items start items)
    · exact .list bracket (.empty stop)
  · intro h
    cases h with
    | bytes quote => exact .inl ⟨quote,rfl,rfl⟩
    | range plain start lo dots hi => exact .inr ⟨plain,.inl ⟨start,_,_,lo,dots,_,hi,rfl⟩⟩
    | list bracket vals =>
      refine .inr ⟨by simpa [bracket] using unquoted,.inr ⟨bracket,?_⟩⟩
      cases vals with
      | empty end_ => exact .inr ⟨end_,rfl,rfl⟩
      | items start items => exact .inl ⟨start,_,items,rfl⟩

end ViveProofs.Parser.Logical
