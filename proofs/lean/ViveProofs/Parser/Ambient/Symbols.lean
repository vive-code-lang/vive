-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Ambient.Formula

/-! Recover the exact spelling of every recognized formula operator.
    C math symbols carry their index in the declared IEEE table. -/
namespace ViveProofs.Parser.Ambient
open Vive.Source.Ambient (Builtin builtin binary?)
open Vive.IEEE

def conversion : InputKind → String
  | .fp .binary32 => "from_f32" | .fp .binary64 => "from_f64"
  | .i32 => "from_i32" | .i64 => "from_i64" | .u32 => "from_u32" | .u64 => "from_u64"

def spelling : Builtin → Option String
  | .convert k => some (conversion k)
  | .integer i => some integerMath[i]
  | .unary i => some unaryMath[i]
  | .binary i => some binaryMath[i]
  | .exponent i => some exponentMath[i]
  | .bits => some "bits"
  | .select => some "select"
  | .unknown => none

theorem math_name (h : mathIndex? names s = some i) : names[i] = s := by
  unfold mathIndex? at h
  cases eq : names.findIdx? (· == s) with
  | none => simp [eq] at h
  | some j =>
    obtain ⟨lt,found,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp eq
    simp [eq,lt] at h
    subst i
    exact eq_of_beq found

private theorem converted (h : InputKind.conversion? s = some k) : conversion k = s := by
  unfold InputKind.conversion? at h
  split at h <;> cases h <;> rfl

theorem recognized (h : builtin s = op) (known : op ≠ .unknown) : spelling op = some s := by
  unfold builtin at h
  repeat' split at h
  all_goals subst op
  all_goals simp only [spelling,Option.some.injEq]
  all_goals first | contradiction | apply converted; assumption | apply math_name; assumption | simp_all

set_option maxRecDepth 8192 in
private theorem table :
    (∀ i : Fin integerMath.size, builtin integerMath[i] = .integer i) ∧
    (∀ i : Fin exponentMath.size, builtin exponentMath[i] = .exponent i) ∧
    (∀ i : Fin unaryMath.size, builtin unaryMath[i] = .unary i) ∧
    (∀ i : Fin binaryMath.size, builtin binaryMath[i] = .binary i) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals repeat first | exact fun i => Fin.elim0 i | apply Fin.cases <;> try rfl

theorem lookup (h : spelling op = some s) : builtin s = op := by
  cases op <;> cases h
  case convert k => cases k <;> first | rfl | rename_i p; cases p <;> rfl
  case integer => exact table.1 _
  case exponent => exact table.2.1 _
  case unary => exact table.2.2.1 _
  case binary => exact table.2.2.2 _
  case select | bits => rfl

theorem spelling_iff : spelling op = some s ↔ op ≠ .unknown ∧ builtin s = op :=
  ⟨fun h => ⟨fun bad => by simp [bad,spelling] at h,lookup h⟩,fun ⟨ok,h⟩ => recognized h ok⟩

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
