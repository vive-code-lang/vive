-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Cell
import ViveProofs.Parser.Family.Grammar.Names

/-! Table rows project to one scalar or a parenthesized nonempty
    sequence of cells. The parameter count distinguishes them. -/
namespace ViveProofs.Parser.Family
open Grammar (Rules Rule Supplies)
open Grammar.Rule (ref literal optional many)
local infixr:60 " ⋅ " => Rule.seq
namespace Form

abbrev item := ref "family-row"
def bracket := literal "[" ⋅ optional (ref "family-lines") ⋅ literal "]"
def staticHead := literal "static" ⋅ literal "for" ⋅ ref "family-parameters" ⋅ literal "in" ⋅ ref "family-rows"

def gap := Rule.token "NEWLINE"
def contents := ref "family-lines" ⋅ optional (literal ",")
def interior := ref "family-lines" ⋅ optional (literal ",") ⋅ gap
def multiline := literal "[" ⋅ gap ⋅ optional interior ⋅ literal "]"

def staticShapes : Rules := [
  ("family-row",cell), ("family-row",paren (sequence cell)), ("family-lines",sequence item),
  ("family-rows",bracket), ("family-rows",multiline), ("static-header",staticHead)]

structure StaticSchema (g : Rules) : Prop extends Schema g where
  rules : Supplies g staticShapes

def staticSchema (g : Rules) : Except String (PLift (StaticSchema g)) := do
  let forms ← schema g
  let extra ← Grammar.supply g staticShapes
  return ⟨forms.down,extra.down⟩

private theorem singleton (h : Cells false s xs t) (one : xs.length = 1) : ∃ w, Value s w t := by
  cases h with
  | nil => cases one
  | @cons _ _ _ _ _ xs _ mark val rest =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj one)
    subst xs; cases rest; cases mark
    exact ⟨_,val⟩

theorem tableRow (valid : StaticSchema g) (raw : Input s) (h : Row tuple n s xs t)
    (nonempty : 0 < n) (single : tuple = false → n = 1) : Syntax g item s t := by
  obtain ⟨size,_,_,a,cells,b⟩ := h
  cases tuple with
  | false =>
    cases a; cases b
    obtain ⟨_,v⟩ := singleton cells (size.trans (single rfl))
    exact (value valid.toSchema raw v).grant (valid.rules _ _ (by simp [staticShapes]))
  | true =>
    obtain ⟨left,rfl⟩ := a
    obtain ⟨right,rfl⟩ := b
    have length : 0 < xs.toList.length := by simpa [size]
    have core := filled valid.toSchema raw.advance cells (List.length_pos_iff.mp length)
    exact ((Syntax.literal left).seq (core.seq (Syntax.literal right))).grant
      (valid.rules _ (paren (sequence cell)) (by simp [staticShapes]))

end Form

end ViveProofs.Parser.Family
