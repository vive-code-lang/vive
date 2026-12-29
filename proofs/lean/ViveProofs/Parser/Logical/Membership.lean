-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Head
import ViveProofs.Text.Prefix

/-! Membership in the logical reader. The right operand can be a
    quoted token, a list of integer constants, or an interval with
    two expressions whose operators bind tighter than comparison. -/
namespace ViveProofs.Parser.Logical
open Vive.Surface
open Vive.Surface.Parser (membership)
open Pass.Recursion (loop)
open scoped Pass.Recursion

inductive Element (child : ExprRule) (xs : Array Expr) (s : Cursor) : ForInStep (Array Expr) → Cursor → Prop
  | last (clear : s.ambiguousMember = false) (value : child 5 s x t) (end_ : (token t).text = "]") :
      Element child xs s (.done (xs.push x)) (advance t)
  | more (clear : s.ambiguousMember = false) (value : child 5 s x t) (comma : (token t).text = ",") :
      Element child xs s (.yield (xs.push x)) (advance t)

inductive Elements (child : ExprRule) (lhs : Expr) (s : Cursor) : Array Expr → Cursor → Prop
  | empty (end_ : (token s).text = "]") : Elements child lhs s #[lhs] (advance s)
  | items (start : (token s).text ≠ "]") (values : Steps (Element child) #[lhs] s xs t) :
      Elements child lhs s xs t

private theorem elements_lift {child other : ExprRule} (f : Lifts (child 5) (other 5) lo hi) (lhs) :
    Lifts (Elements child lhs) (Elements other lhs) lo hi := by
  have step xs : Lifts (Element child xs) (Element other xs) lo hi := by
    intro s x t h
    cases h with
    | last clear val close => exact ((f val).after .advance).map fun v => .last clear v close
    | more clear val comma => exact ((f val).after .advance).map fun v => .more clear v comma
  intro s xs t h
  cases h with
  | empty close => exact .known .advance (.empty close)
  | items start vals => exact (Lifts.steps step vals).map (.items start)

inductive Membership (child : ExprRule) (op : Token) (lhs : Expr) (s : Cursor) : Expr → Cursor → Prop
  | bytes (quote : Vive.Core.ByteLiterals.quoted (token s).text) :
      Membership child op lhs s (.call {op with text := "in bytes"} #[lhs,.name (token s)]) (advance s)
  | list (bracket : (token s).text = "[") (values : Elements child lhs (advance s) xs t) :
      Membership child op lhs s (.call {op with text := "in []"} xs) t
  | range (plain : Vive.Core.ByteLiterals.quoted (token s).text = false) (bound : (token s).text ≠ "[")
      (low : child 5 s a u) (dots : (token u).text = ".." ∨ (token u).text = "..=")
      (high : child 5 (advance u) b t) :
      Membership child op lhs s (.call {op with text := "in " ++ (token u).text} #[lhs,a,b]) t

theorem member_lifts {child other : ExprRule} (f : Lifts (child 5) (other 5) lo hi) (op lhs) :
    Lifts (Membership child op lhs) (Membership other op lhs) lo hi := by
  intro s x t read
  cases read with
  | bytes quote => exact .known .advance (.bytes quote)
  | list bracket vals => exact ((elements_lift f lhs vals).before .advance).map (.list bracket)
  | range plain bound a dots b =>
    exact ((f a).after .advance).seq (f b) fun x y => .range plain bound x dots y

private theorem reads_memberStart {x : Unit} :
    Reads checkMemberStart s x t ↔ s.ambiguousMember = false ∧ s = t := by
  cases x
  simp [checkMemberStart, reads_ite, and_assoc]

private theorem run (op lhs) :
    ∃ step : Array Expr → Parse (ForInStep (Array Expr)),
      (membership op lhs = (do
        if Vive.Core.ByteLiterals.quoted (← peek).text then
          return .call {op with text := "in bytes"} #[lhs,.name (← take)]
        if ← accept "[" then
          let mut args := #[lhs]
          unless ← accept "]" do args ← loop step args
          return .call {op with text := "in []"} args
        let low ← expression 5
        let inclusive ← accept "..="
        unless inclusive do expect ".."
        let high ← expression 5
        return .call {op with text := if inclusive then "in ..=" else "in .."} #[lhs,low,high])) ∧
      (∀ xs s out t, Reads (step xs) s out t ↔ Element ReadExpr xs s out t) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · rw [Parser.membership]
    simp only [forIn_eq,bind_pure]
    exact rfl
  · intro xs s out t
    simp only [reads_bind,reads_memberStart,reads_ite,reads_pure,
      reads_expect,accept_bind,and_assoc,exists_and_left,exists_eq_left']
    simp [and_assoc,exists_and_left]
    constructor
    · rintro ⟨clear,_,_,value,⟨_,comma,rfl,rfl⟩ | ⟨stop,rfl,rfl⟩⟩
      · exact .more clear value comma
      · exact .last clear value stop
    · intro h
      cases h with
      | more clear value comma => exact ⟨clear,_,_,value,.inl ⟨by simp [comma],comma,rfl,rfl⟩⟩
      | last clear value close => exact ⟨clear,_,_,value,.inr ⟨close,rfl,rfl⟩⟩

private theorem unquoted : Vive.Core.ByteLiterals.quoted "[" = false := by decide

theorem membership_iff : Reads (membership op lhs) s e t ↔ Membership ReadExpr op lhs s e t := by
  obtain ⟨step,eq,rule⟩ := run op lhs
  rw [eq]
  simp only [reads_bind,reads_peek,reads_take,reads_ite,reads_expect,reads_pure,accept_bind,
    and_assoc,exists_and_left,exists_eq_left',loop_iff,Steps.congr rule]
  simp [and_assoc,exists_and_left]
  constructor
  · rintro (⟨quote,rfl,rfl⟩ | ⟨plain,rest⟩)
    · exact .bytes quote
    rcases rest with ⟨start,_,u,lo,rest⟩ | ⟨bracket,rest⟩
    · rcases rest with ⟨_,dots,_,hi,rfl⟩ | ⟨dots,_,hi,rfl⟩
      · rw [show "in .." = "in " ++ (token u).text by rw [dots]; rfl]
        exact .range plain start lo (.inl dots) hi
      · rw [show "in ..=" = "in " ++ (token u).text by rw [dots]; rfl]
        exact .range plain start lo (.inr dots) hi
    rcases rest with ⟨start,_,items,rfl⟩ | ⟨stop,rfl,rfl⟩
    · exact .list bracket (.items start items)
    · exact .list bracket (.empty stop)
  · intro h
    cases h with
    | bytes quote => exact .inl ⟨quote,rfl,rfl⟩
    | range plain start lo dots hi =>
      refine .inr ⟨plain,.inl ⟨start,_,_,lo,?_⟩⟩
      cases dots with
      | inl h => exact .inl ⟨by rw [h]; decide,h,_,hi,by rw [h]; rfl⟩
      | inr h => exact .inr ⟨h,_,hi,by rw [h]; rfl⟩
    | list bracket vals =>
      refine .inr ⟨by simpa [bracket] using unquoted,.inr ⟨bracket,?_⟩⟩
      cases vals with
      | empty end_ => exact .inr ⟨end_,rfl,rfl⟩
      | items start items => exact .inl ⟨start,_,items,rfl⟩

end ViveProofs.Parser.Logical
