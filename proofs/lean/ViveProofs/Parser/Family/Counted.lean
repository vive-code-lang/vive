-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Table

/-! A literal count selects one scalar row for every ordinal below it. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def limitText (scope : Option Frame.Family.Scope) (name : String) :=
  (scope.map fun env => if Vive.Identifier.valid name then env.collection name else name).getD name

def Counted (arity : Nat) (s : Cursor) (rows : Array (Array String)) (t : Cursor)
    (scope : Option Frame.Family.Scope := none) :=
  let text := limitText scope (token (advance s)).text
  (token s).text = ".." ∧ arity = 1 ∧ ∃ n, text.front.isDigit ∧ Grammar.Lexical.Integer text n ∧
    rows = Frame.Family.indicesTo n ∧ t = advance (advance s)

theorem ordinal_at (n i : Nat) :
    (Frame.Family.indicesTo n)[i]? = if i < n then some #[toString i] else none := by
  unfold Frame.Family.indicesTo
  split <;> simp_all

def SelectRows (scope : Option Frame.Family.Scope) (tuple : Bool) (arity : Nat) (s : Cursor)
    (rows : Array (Array String)) (t : Cursor) :=
  Counted arity s rows t scope ∨ (token s).text ≠ ".." ∧ Table scope tuple arity s rows t

private theorem readNumber : Reads (number x) s n t ↔ Grammar.Lexical.Integer x.text n ∧ s = t :=
  finish_iff.symm.trans (Grammar.Lexical.number_iff ..)

theorem selectRows_iff :
    Reads (Frame.Family.selection scope tuple n) s rows t ↔ SelectRows scope tuple n s rows t := by
  by_cases dots : (token s).text = ".."
  · by_cases one : n = 1
    · by_cases digit : (limitText scope (token (advance s)).text).front.isDigit
      all_goals unfold limitText at digit
      · simp [Frame.Family.selection,SelectRows,Counted,limitText,readNumber,dots,one,digit,and_assoc,exists_and_left]
        constructor <;> rintro ⟨k,h,a,b⟩ <;> exact ⟨k,h,b.symm,a.symm⟩
      · simp [Frame.Family.selection,SelectRows,Counted,limitText,dots,one,digit,and_assoc,exists_and_left]
    · simp [Frame.Family.selection,SelectRows,Counted,limitText,dots,one,and_assoc,exists_and_left]
  · simp [Frame.Family.selection,SelectRows,Counted,limitText,table_iff,dots,and_assoc,exists_and_left]

theorem SelectRows.span (h : SelectRows scope tuple n s rows t) (positive : 0 < n) : Span s t ∧ s.pos < t.pos := by
  rcases h with ⟨_,_,_,_,_,_,rfl⟩ | ⟨_,lit⟩
  · exact ⟨Span.advance.trans .advance,by simp [advance]; omega⟩
  · exact lit.span positive

theorem SelectRows.width (h : SelectRows scope tuple n s rows t) (positive : 0 < n)
    (present : xs ∈ rows.toList) : xs.size = n := by
  rcases h with ⟨_,rfl,_,_,_,rfl,_⟩ | ⟨_,lit⟩
  · simp only [Frame.Family.indicesTo,Array.toList_map,List.mem_map] at present
    obtain ⟨_,_,rfl⟩ := present
    simp
  · exact lit.width positive present

end ViveProofs.Parser.Family
