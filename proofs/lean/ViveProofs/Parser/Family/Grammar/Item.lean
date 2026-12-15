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

def rangeOp := Rule.alt (literal "..") (literal "..=")
def counted := optional (ref "family-bound") ⋅ rangeOp ⋅ ref "family-bound"
def namedRows := ref "catalog-name" ⋅ optional opening
def staticHead := literal "static" ⋅ literal "for" ⋅ ref "family-parameters" ⋅ literal "in" ⋅ ref "family-rows"

def gap := Rule.token "NEWLINE"
def contents := ref "family-lines" ⋅ optional (literal ",")
def bracket := literal "[" ⋅ optional (ref "family-lines" ⋅ optional gap) ⋅ literal "]"
def interior := ref "family-lines" ⋅ optional (optional (literal ",") ⋅ gap)
def multiline := literal "[" ⋅ gap ⋅ optional interior ⋅ literal "]"

abbrev staticItem := ref "static-family-row"

def staticShapes : Rules := [
  ("static-family-row",adjacentItems rowCell), ("static-family-row",paren (sequence rowCell)),
  ("family-lines",sequence staticItem),
  ("family-bound",Rule.token "INT"), ("family-range",counted), ("family-rows",ref "family-range"),
  ("named-rows",namedRows), ("family-rows",ref "named-rows"), ("family-body-rows",ref "family-rows"),
  ("family-rows",bracket), ("family-rows",multiline), ("static-header",staticHead)]

structure StaticSchema (g : Rules) : Prop extends Schema g where
  rules : Supplies g staticShapes

def staticSchema (g : Rules) : Except String (PLift (StaticSchema g)) := do
  let forms ← schema g
  let extra ← Grammar.supply g staticShapes
  return ⟨forms.down,extra.down⟩

private theorem tailCells (valid : Schema g) (raw : Input s)
    (h : RowCells RowValue false flag s xs t) (unmarked : flag = false) : Syntax g (many rowCell) s t := by
  induction h with
  | nil => exact .none
  | cons mark v _ ih =>
    rw [unmarked] at mark
    cases mark
    exact (rowValue valid raw v).more (ih (raw.span v.span.1) rfl)

private theorem bareCells (valid : Schema g) (raw : Input s)
    (h : RowCells RowValue false false s xs t) (nonempty : xs ≠ []) : Syntax g (adjacentItems rowCell) s t := by
  cases h with
  | nil => contradiction
  | cons mark v rest =>
    cases mark
    exact (rowValue valid raw v).seq (tailCells valid (raw.span v.span.1) rest rfl)

theorem tableRow (valid : StaticSchema g) (raw : Input s) (h : Row tuple n s xs t)
    (nonempty : 0 < n) : Syntax g staticItem s t := by
  obtain ⟨size,_,_,a,cells,b⟩ := h
  cases tuple with
  | false =>
    cases a; cases b
    have length : 0 < xs.toList.length := by simpa [size]
    have bare := bareCells valid.toSchema raw cells (List.length_pos_iff.mp length)
    exact bare.grant (valid.rules _ _ (by simp [staticShapes]))
  | true =>
    obtain ⟨left,rfl⟩ := a
    obtain ⟨right,rfl⟩ := b
    have length : 0 < xs.toList.length := by simpa [size]
    have core := filled valid.toSchema raw.advance cells (List.length_pos_iff.mp length)
    exact ((Syntax.literal left).seq (core.seq (Syntax.literal right))).grant
      (valid.rules _ (paren (sequence rowCell)) (by simp [staticShapes]))

end Form

end ViveProofs.Parser.Family
