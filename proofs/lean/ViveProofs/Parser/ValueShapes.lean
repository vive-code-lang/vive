-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Priority
import ViveProofs.Grammar.Shapes

/-! Infix and numeric operators shared by expressions and static tables. -/
namespace ViveProofs.Parser.ValueShapes
open Grammar (Rules Supplies)
open Grammar.Rule (literal ref)

def operatorKind (power : Nat) := if 5 ≤ power then "numeric-op" else "infix-op"
def operators : Rules := ("infix-op",ref "numeric-op") ::
  precedences.map fun row => (operatorKind row.2, literal row.1)

theorem operator_grant (forms : Supplies g operators) (op : 0 < priority word) :
    Grammar.Grants g (operatorKind (priority word)) (literal word) :=
  forms _ _ (.tail _ (List.mem_map.mpr ⟨_,priority_mem op,rfl⟩))

theorem numeric_grant (forms : Supplies g operators) (op : 5 ≤ priority word) :
    Grammar.Grants g "numeric-op" (literal word) := by
  unfold Grammar.Grants
  intro α v xs d
  have h := operator_grant forms (word := word) (by omega) v d
  simpa [operatorKind,op] using h

theorem infix_grant (forms : Supplies g operators) (op : 0 < priority word) :
    Grammar.Grants g "infix-op" (literal word) := by
  intro α v xs h
  have item := operator_grant forms op v h
  by_cases high : 5 ≤ priority word
  · apply forms "infix-op" (ref "numeric-op") (.head _) v
    simpa [operatorKind,high] using item
  · simpa [operatorKind,high] using item

end ViveProofs.Parser.ValueShapes
