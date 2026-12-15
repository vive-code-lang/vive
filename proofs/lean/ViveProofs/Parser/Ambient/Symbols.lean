-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Ambient.Formula

/-! Recover the exact spelling of every recognized formula operator.
    C math symbols carry their index in the declared IEEE table. -/
namespace ViveProofs.Parser.Ambient
open Vive.Source.Ambient (binary?)
open Vive.IEEE

theorem recognized (h : builtin? s = some op) : op.spelling = s := by
  have hit := List.find?_some (p := fun op : Builtin => op.spelling == s) (a := op) h
  exact eq_of_beq hit

set_option maxRecDepth 8192 in
theorem lookup (op : Builtin) : builtin? op.spelling = some op := by
  cases op <;> try rfl
  case convert k => cases k <;> first | rfl | rename_i p; cases p <;> rfl
  all_goals rename_i i; revert i
  all_goals repeat first | exact fun i => Fin.elim0 i | apply Fin.cases <;> try rfl

theorem spelling_iff : Builtin.spelling op = s ↔ builtin? s = some op :=
  ⟨fun h => h ▸ lookup op,recognized⟩

inductive Operator : String → (Expression → Expression → Expression) → Prop where
  | compare (op : Comparison) (name : s = op.symbol) : Operator s (Expression.compare op)
  | binary (op : Binary) (name : s = op.symbol) : Operator s (Expression.binary op)
  | both : Operator "&&" (Expression.logical .conjunction)
  | either : Operator "||" (Expression.logical .disjunction)

theorem operator_iff : binary? s = some op ↔ Operator s op := by
  constructor
  · intro h
    unfold binary? Comparison.ofSymbol? Binary.ofSymbol? at h
    split at h
    · rename_i cmp name
      cases h
      split at name <;> cases name <;> exact .compare _ rfl
    · split at h
      · rename_i bin name
        cases h
        split at name <;> cases name <;> exact .binary _ rfl
      · split at h <;> cases h <;> first | exact .both | exact .either
  · intro h
    cases h with
    | compare cmp name => subst s; cases cmp <;> rfl
    | binary bin name => subst s; cases bin <;> rfl
    | both | either => rfl

end ViveProofs.Parser.Ambient
