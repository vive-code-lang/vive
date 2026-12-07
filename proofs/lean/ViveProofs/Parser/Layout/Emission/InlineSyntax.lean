-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Inline
import ViveProofs.Grammar.Layout
import ViveProofs.Grammar.Shapes

/-! A selected inline branch combines a condition and a complete statement.
    The child supplies the newline of the whole authored line. -/
namespace ViveProofs.Parser.Layout.Emission.Inline
open Vive.Surface (Token)
open Grammar (Rule Rules Derives)
open Grammar.Layout (vocabulary)
open Grammar.Rule (ref literal)
local infixr:60 " ⋅ " => Rule.seq

def shape := Rule.optional (literal "else") ⋅ literal "if" ⋅ ref "logical-condition" ⋅ literal "then" ⋅ ref "logical-line"

def Declared (g : Rules) :=
  g.lookup "logical-inline" = some shape ∧ Grammar.grants g "logical-control" (ref "logical-inline")

instance : Decidable (Declared g) := by unfold Declared; infer_instance

private theorem marks (h : Inline ts deep pos) :
    Has ts (start ts) "if" ∧ Has ts pos "then" ∧ start ts < pos := by
  obtain ⟨_,first,i,_,found,word,_,_,at_⟩ := h
  have lower := found.2.2.1
  refine ⟨first,?_,by omega⟩
  have inside := word.index
  simp only [Array.size_extract,Nat.min_self] at inside
  simpa only [Has,Array.getElem?_extract,Nat.min_self,if_pos inside,Nat.add_comm (start ts) i,at_] using word

private theorem lit (hit : Has ts i w) (kw : w = "else" ∨ w = "if" ∨ w = "then") :
    Derives g vocabulary (literal w) [ts[i]!] := by
  have name : ts[i]!.text = w := by simpa [Has,hit.index,getElem!_pos ts i hit.index] using hit
  apply Derives.literal
  rcases kw with rfl | rfl | rfl <;> simp [vocabulary,Grammar.Layout.marker,Grammar.Lexical.vocabulary,name]

private theorem cut (ts : Array Token) (le : lo ≤ j) (valid : j < ts.size) :
    (ts.extract lo ts.size).toList =
      (ts.extract lo j).toList ++ [ts[j]!] ++ (ts.extract (j+1) ts.size).toList := by
  rw [getElem!_pos ts j valid,←Array.push_toList,←Array.extract_succ_right (by omega) valid,
    ←Array.toList_append,Array.extract_append_extract,Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]

theorem logical_control (h : Inline ts deep pos) (grammar : Declared g)
    (test : Derives g vocabulary (ref "logical-condition") (ts.extract (start ts+1) pos).toList)
    (body : Derives g vocabulary (ref "logical-line") ((ts.extract (pos+1) ts.size).toList ++ [nl])) :
    Derives g vocabulary (ref "logical-control") (ts.toList ++ [nl]) := by
  obtain ⟨first,mid,ordered⟩ := marks h
  have opt : Derives g vocabulary (Rule.optional (literal "else")) (ts.extract 0 (start ts)).toList := by
    unfold start
    split
    · rename_i yes
      rw [Array.extract_succ_right (j:=0) (by omega) yes.index,Array.push_toList]
      simpa [getElem!_pos ts 0 yes.index] using (Derives.present (lit (g:=g) yes (.inl rfl)))
    · simpa using (Derives.absent (g:=g) (v:=vocabulary) (a:=literal "else"))
  apply Grammar.grants_sound grammar.2
  apply Derives.ref grammar.1
  have all := opt.seq ((lit first (.inr (.inl rfl))).seq (test.seq ((lit mid (.inr (.inr rfl))).seq body)))
  have head := cut ts (Nat.zero_le (start ts)) first.index
  rw [Array.extract_size] at head
  rw [head,cut ts ordered mid.index]
  simpa only [shape,List.append_assoc] using all

end ViveProofs.Parser.Layout.Emission.Inline

namespace ViveProofs.Parser.Layout.Emission.Alternate
open Grammar (Rule Rules Derives)
open Grammar.Layout (vocabulary)
open Grammar.Rule (ref literal)

def shape := Rule.seq (literal "else") (ref "logical-line")

def Declared (g : Rules) :=
  g.lookup "logical-alternate" = some shape ∧ Grammar.grants g "logical-control" (ref "logical-alternate")

instance : Decidable (Declared g) := by unfold Declared; infer_instance

theorem logical_control (h : Alternate ts deep) (grammar : Declared g)
    (body : Derives g vocabulary (ref "logical-line") ((ts.extract 1 ts.size).toList ++ [nl])) :
    Derives g vocabulary (ref "logical-control") (ts.toList ++ [nl]) := by
  have first := h.2.1
  apply Grammar.grants_sound grammar.2
  apply Derives.ref grammar.1
  have head := Inline.cut ts (Nat.le_refl 0) first.index
  rw [Array.extract_size] at head
  rw [head]
  simpa [shape] using (Inline.lit first (.inl rfl)).seq body

end ViveProofs.Parser.Layout.Emission.Alternate
