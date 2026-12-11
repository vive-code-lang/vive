-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Ground
import ViveProofs.Execution.Specialization.Leaves

/-! Lexical occurrences of structural keys in resolved source programs. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

def WordAt (scope : OperandScope) (name : String) := ∀ i, scope.index name = .ok i → (scope.slot i).ty = .word

private theorem measure (kind : StorageMeasure) : LocalOp (kind.op i j) := by
  cases kind <;> rfl

private theorem place : LocalOp (Op.readPlace dst src ty path) := by
  unfold Op.readPlace
  repeat' first | rfl | split

private theorem comparing (cmp : WordAt d a) : Ensures LocalOp (do
    let j ← d.index a
    let t := (d.slot j).ty
    Requirements.Property.key.check records t
    let k ← d.typed b t
    if t == .word then return .bin .order (← d.typed out .word) (.reg j) (.reg k)
    return .compareKeys (← d.typed out .word) j k) := by
  apply ensures_bind.mpr
  intro j hit
  simp only [cmp _ hit,beq_self_eq_true,if_true]
  ordinaryResult

private theorem keyed (rows : Ground (WordAt d) (words ++ suffix)) : Ensures LocalOp (resolveKeyOp p d words) := by
  unfold resolveKeyOp
  dsimp only []
  split
  all_goals first
    | solve | simp [Ground,heads] at rows
    | exact comparing rows.concrete
    | exact ensures_throw _

private theorem ordinary (rows : Ground (WordAt d) (words ++ suffix)) : Ensures LocalOp (resolveOrdinaryOp p d words) := by
  sectionCases resolveOrdinaryOp using
    simp only [malformedInstruction,ensures_throw,keyed rows,Specialization.word,storage]
  case pack | unpack => exact product
  case inject | «case» => exact variant
  case view_open | view_int_bytes => unfold openView; ordinaryResult
  all_goals ordinaryResult
  all_goals first | exact place | exact measure _

theorem Ground.resolve {suffix : List String} (rows : Ground (WordAt d) (words ++ suffix)) : Ensures LocalOp (resolveOp p d words) := by
  unfold resolveOp
  repeat' first
    | simp only [pure_bind,bind_pure,Specialization.integer,Specialization.lane,Specialization.float,ordinary rows]
    | split
    | exact ensures_throw _
  all_goals ordinaryResult

end ViveProofs.Execution.Specialization
