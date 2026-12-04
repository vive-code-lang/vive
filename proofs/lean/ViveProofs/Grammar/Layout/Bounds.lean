-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout.Input

/-! A declaration table has an opening bracket at the end
    of its header line and a closing bracket on its own line.
    These pairwise conditions record their physical boundaries
    independently of the parser's choice of table items. -/
namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

def Separates (x y : Token) :=
  (x.text = "[" → x.line < y.line ∧ y.text ≠ "[") ∧ (y.text = "]" → x.line < y.line ∧ x.text ≠ "]")

def Spaced : List Token → Prop
  | [] => False
  | x::xs => x.column = 1 ∧ tableStart x xs ∧ (x::xs).Pairwise Separates

structure Brackets where
  first : Token
  before : List Token
  left : Token
  body : List Token
  right : Token

namespace Brackets

def lead (p : Brackets) := p.first :: p.before

def raw (p : Brackets) := p.lead ++ (p.left :: (p.body ++ [p.right]))

def suffix (body : List Token) := if body.isEmpty then [] else [newline body.getLast!]

def wrapped (p : Brackets) :=
  p.left :: newline p.left :: (p.body ++ suffix p.body ++ [p.right])

def placed (p : Brackets) := p.lead ++ p.wrapped ++ [newline p.right]

def Plain (t : Token) := t.text ≠ "[" ∧ t.text ≠ "]"

structure Bounds (p : Brackets) : Prop where
  margin : p.first.column = 1
  start : tableStart p.first (p.before ++ p.left :: (p.body ++ [p.right]))
  left : p.left.text = "["
  right : p.right.text = "]"
  pre : ∀ x ∈ p.lead, Plain x
  body : ∀ x ∈ p.body, Plain x
  open_ : ∀ x ∈ p.body ++ [p.right], p.left.line < x.line
  close_ : ∀ x ∈ p.body, x.line < p.right.line

theorem bounds {p : Brackets} (h : Spaced p.raw) (left : p.left.text = "[") (right : p.right.text = "]") : Bounds p := by
  obtain ⟨a,b,all⟩ := h
  change (p.lead ++ (p.left :: (p.body ++ [p.right]))).Pairwise Separates at all
  obtain ⟨_,inside,pre⟩ := List.pairwise_append.mp all
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp inside
  have end_ := (List.pairwise_append.mp rest).2.2
  refine ⟨a,b,left,right,?_,?_,?_,?_⟩
  · intro x mem
    have lo := pre x mem p.left (by simp)
    have hi := pre x mem p.right (by simp)
    exact ⟨fun h => (lo.1 h).2 left,(hi.2 right).2⟩
  · intro x mem
    have lo := first x (List.mem_append_left _ mem)
    have hi := end_ x mem p.right (by simp)
    exact ⟨(lo.1 left).2,(hi.2 right).2⟩
  · exact fun t mem => ((first t mem).1 left).1
  · exact fun t mem => ((end_ t mem p.right (by simp)).2 right).1

end Brackets

end ViveProofs.Grammar.Layout
