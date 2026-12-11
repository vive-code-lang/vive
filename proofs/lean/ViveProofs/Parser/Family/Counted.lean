-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Table

/-! A static range selects one scalar row per integer in a half-open interval. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def RangeBound (scope : Option Frame.Family.Scope) (s : Cursor) (n : Nat) :=
  let name := (token s).text
  let text := (scope.map fun env => if Vive.Identifier.valid name then env.collection name else name).getD name
  text.front.isDigit ∧ Grammar.Lexical.Integer text n

def ExplicitRange (s : Cursor) :=
  (token s 1).text = ".." ∧ (token s).line = (token s 1).line

def RangeStart (scope : Option Frame.Family.Scope) (s : Cursor) (lo : Nat) (dots : Cursor) :=
  if (token s).text = ".." then 0 = lo ∧ s = dots
  else ExplicitRange s ∧ RangeBound scope s lo ∧ advance s = dots

def Counted (arity : Nat) (s : Cursor) (rows : Array (Array String)) (t : Cursor)
    (scope : Option Frame.Family.Scope := none) :=
  arity = 1 ∧ ∃ lo dots hi, RangeStart scope s lo dots ∧ RangeBound scope (advance dots) hi ∧
    advance (advance dots) = t ∧ Frame.Family.rangeRows lo hi = rows

theorem ordinal_at (lo hi i : Nat) :
    (Frame.Family.rangeRows lo hi)[i]? = if i < hi-lo then some #[toString (lo+i)] else none := by
  simp [Frame.Family.rangeRows,Array.getElem?_ofFn]

def SelectRows (scope : Option Frame.Family.Scope) (tuple : Bool) (arity : Nat) (s : Cursor)
    (rows : Array (Array String)) (t : Cursor) :=
  Counted arity s rows t scope ∨ ((token s).text ≠ ".." ∧ ¬ExplicitRange s) ∧ Table scope tuple arity s rows t

private theorem readNumber : Reads (number x) s n t ↔ Grammar.Lexical.Integer x.text n ∧ s = t :=
  finish_iff.symm.trans (Grammar.Lexical.number_iff ..)

private theorem rangeBound_iff :
    Reads (Frame.Family.rangeBound scope part) s n t ↔ RangeBound scope s n ∧ advance s = t := by
  simp [Frame.Family.rangeBound,RangeBound,reads_ite,readNumber,and_assoc,exists_and_left]

private theorem explicit_iff : Frame.Family.explicitRange (token s) (token s 1) ↔ ExplicitRange s := by
  simp [Frame.Family.explicitRange,ExplicitRange]

theorem selectRows_iff :
    Reads (Frame.Family.selection scope tuple n) s rows t ↔ SelectRows scope tuple n s rows t := by
  by_cases fromZero : (token s).text = ".."
  · simp [Frame.Family.selection,SelectRows,Counted,RangeStart,fromZero,rangeBound_iff,reads_ite,and_assoc,exists_and_left]
  · cases start : Frame.Family.explicitRange (token s) (token s 1)
    all_goals simp [Frame.Family.selection,SelectRows,Counted,RangeStart,fromZero,←explicit_iff,start,
      rangeBound_iff,reads_ite,table_iff,and_left_comm,and_assoc,exists_and_left]

theorem SelectRows.span (h : SelectRows scope tuple n s rows t) (positive : 0 < n) : Span s t ∧ s.pos < t.pos := by
  rcases h with ⟨_,_,dots,_,lo,_,rfl,_⟩ | ⟨_,lit⟩
  · have before : Span s dots := by
      unfold RangeStart at lo
      split at lo
      · rw [← lo.2]; exact .refl
      · rw [← lo.2.2]; exact .advance
    exact ⟨(before.trans .advance).trans .advance,by simp [advance]; have := before.forward; omega⟩
  · exact lit.span positive

theorem SelectRows.width (h : SelectRows scope tuple n s rows t) (positive : 0 < n)
    (present : xs ∈ rows.toList) : xs.size = n := by
  rcases h with ⟨rfl,_,_,_,_,_,_,rfl⟩ | ⟨_,lit⟩
  · simp only [Frame.Family.rangeRows,Array.toList_ofFn,List.mem_ofFn] at present
    obtain ⟨_,rfl⟩ := present
    simp
  · exact lit.width positive present

end ViveProofs.Parser.Family
