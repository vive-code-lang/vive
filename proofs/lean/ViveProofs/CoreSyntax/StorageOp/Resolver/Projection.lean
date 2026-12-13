-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Bodies
import Vive.Core.IR.Traversal
import Vive.Core.Typing.Operands
import ViveProofs.Text.Prefix
import ViveProofs.Text.Scan

/-! A read-only field error names the final prohibited operand
    in traversal order. The list of typed operand roles records
    that order in reverse. -/
namespace ViveProofs.CoreSyntax.StorageOp.Resolver.Projection
open Vive.Core
open Check (OperandScope)

theorem candidate_eq (s : String) :
    FieldProjection.candidate s = (s.utf8ByteSize ≥ 3 && s.contains '.') := by
  rw [FieldProjection.candidate,Text.scan_contains]

abbrev Use := IR.Role × Nat

def Mutates (r : IR.Role) := r = .write ∨ r = .update ∨ r = .take

def Protected (s : OperandScope) (x : Use) :=
  Mutates x.1 ∧ ∃ tail, (s.slot x.2).name.toList = "field '".toList ++ tail

def marked (s : OperandScope) (x : Use) :=
  (x.1 matches .write | .update | .take) && FieldProjection.isActual (s.slot x.2).name

theorem marked_iff : marked s x ↔ Protected s x := by
  obtain ⟨role,i⟩ := x
  cases role <;> simp [marked,Protected,Mutates,FieldProjection.isActual,Text.isPrefixOf_eq,Text.startsWith_iff]

def last (s : OperandScope) (xs : List Use) :=
  (xs.find? (marked s)).map fun u => (s.slot u.2).name

def Last (s : OperandScope) (xs : List Use) (n : String) :=
  ∃ u, Protected s u ∧ (s.slot u.2).name = n ∧
    ∃ before after, xs = before ++ u::after ∧ ∀ x ∈ before, ¬Protected s x

theorem last_iff : last s xs = some n ↔ Last s xs n := by
  simp [last,Last,List.find?_eq_some_iff_append,←marked_iff,and_assoc,and_left_comm,and_comm]

theorem absent : last s xs = none ↔ ∀ u ∈ xs, ¬Protected s u := by
  simp [last,←marked_iff]

theorem fold (s : OperandScope) (op : Op) :
    op.foldOperands none (fun found r i => if marked s (r,i) then some (s.slot i).name else found)
      (fun acc _ => acc) = last s (Typing.operands op).1 := by
  apply Operation.foldOperands_rel op (fun (val : Option String) (xs : List Use × List Nat) => val = last s xs.1)
  · rfl
  · intro role i v xs ih
    cases h : marked s (role,i) <;> simp [last,h,ih]
  · intro w v xs ih
    cases w <;> exact ih

end ViveProofs.CoreSyntax.StorageOp.Resolver.Projection
