-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Arguments

/-! A bracket list contains ordered expressions. A comma may follow each
    expression. The closing bracket ends the list, including an empty one. -/
namespace ViveProofs.Parser.Logical
open Vive.Surface
open scoped Pass.Recursion

inductive BracketItem (child : ExprRule) (xs : Array Expr) (s : Cursor) :
    ForInStep (Array Expr) → Cursor → Prop where
  | close (end_ : (token s).text = "]") : BracketItem child xs s (.done xs) (advance s)
  | comma (open_ : (token s).text ≠ "]") (live : (token s).text ≠ "<eof>") (value : child 1 s e t) (sep : (token t).text = ",") :
      BracketItem child xs s (.yield (xs.push e)) (advance t)
  | plain (open_ : (token s).text ≠ "]") (live : (token s).text ≠ "<eof>") (value : child 1 s e t) (sep : (token t).text ≠ ",") :
      BracketItem child xs s (.yield (xs.push e)) t

def Bracket (child : ExprRule) (s : Cursor) (e : Expr) (t : Cursor) :=
  ∃ xs, Steps (BracketItem child) #[] (advance s) xs t ∧ e = .call {token s with text := "[]"} xs

theorem bracket_lifts {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) :
    Lifts (Bracket child) (Bracket other) lo hi := by
  have step xs : Lifts (BracketItem child xs) (BracketItem other xs) (advance lo) hi := by
    intro s y t h
    cases h with
    | close end_ => exact .known .advance (.close end_)
    | comma op live v comma => exact ((f v).after .advance).map fun e => .comma op live e comma
    | plain op live v gap => exact (f v).map fun e => .plain op live e gap
  rintro s e t ⟨xs,items,eq⟩
  exact (Lifts.steps step items).lead.map fun h => ⟨xs,h,eq⟩

private def item (xs : Array Expr) : Parse (ForInStep (Array Expr)) := do
  if !(← accept "]") then
    let t ← peek
    if t.text == "<eof>" then syntaxError t "expected ']'"
    let e ← expression
    let _ ← accept ","
    return .yield (xs.push e)
  else return .done xs

private theorem item_iff (xs s y t) : Reads (item xs) s y t ↔ BracketItem ReadExpr xs s y t := by
  rw [item,accept_bind]
  simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,reads_pure,reads_bind,
    reads_peek,and_assoc,exists_and_left,exists_eq_left']
  by_cases eof : (token s).text = "<eof>"
  · simp [eof]
    intro h; cases h <;> simp_all
  simp [eof,reads_bind,and_assoc,exists_and_left]
  constructor
  · rintro (⟨end_,rfl,rfl⟩ | ⟨op,_,_,v,next_,rfl⟩)
    · exact .close end_
    rcases next_ with ⟨gap,rfl⟩ | ⟨comma,rfl⟩
    · exact .plain op eof v gap
    · exact .comma op eof v comma
  · intro h
    cases h with
    | close end_ => exact .inl ⟨end_,rfl,rfl⟩
    | comma op _ v sep => exact .inr ⟨op,_,_,v,.inr ⟨sep,rfl⟩,rfl⟩
    | plain op _ v gap => exact .inr ⟨op,_,_,v,.inl ⟨gap,rfl⟩,rfl⟩

theorem bracket_iff : Reads (Vive.Surface.Parser.primary (token s) true "[") s e t ↔ Bracket ReadExpr s e t := by
  have impl : Vive.Surface.Parser.primary (token s) true "[" = (do
      let t ← take
      return .call {t with text := "[]"} (← Pass.Recursion.loop item #[])) := by
    rw [Vive.Surface.Parser.primary]
    unfold item Vive.Surface.Parser.brackets
    simp only [Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind,forIn_eq]
  rw [impl]
  simp [Bracket,reads_bind,reads_take,loop_iff,Steps.congr item_iff,and_assoc,exists_and_left,eq_comm]

end ViveProofs.Parser.Logical
