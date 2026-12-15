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

private theorem keyed (rows : Ground (WordAt d) (words ++ suffix))
    (args : ∀ x ∈ words, CoreSyntax.Decode.operand x) : Ensures LocalOp (resolveKeyOp p d words) := by
  unfold resolveKeyOp
  dsimp only []
  split
  all_goals first
    | solve | simp [Ground,heads] at rows
    | exact ensures_throw _
    | apply ensures_bind.mpr
      intro j hit
      first
        | have word := rows.concrete j hit
          simp only [word,beq_self_eq_true,if_true]
        | obtain ⟨word,_,ne⟩ := rows.tested (args _ (by simp))
          simp only [word _ hit,beq_self_eq_true,bne_iff_ne.mpr ne,Bool.true_and,if_true]
      simp only [ensures_bind,ensures_pure]
      intros
      rfl

private theorem ordinary (rows : Ground (WordAt d) (words ++ suffix))
    (args : ∀ x ∈ words, CoreSyntax.Decode.operand x) : Ensures LocalOp (resolveOrdinaryOp p d words) := by
  sectionCases resolveOrdinaryOp using
    simp only [malformedInstruction,ensures_throw,keyed rows args,Specialization.word,storage]
  case pack | unpack => exact product
  case inject | «case» => exact variant
  case view_open | view_int_bytes => unfold openView; ordinaryResult
  all_goals ordinaryResult
  all_goals first | exact place | exact measure _

theorem Ground.resolve {suffix : List String} (rows : Ground (WordAt d) (words ++ suffix))
    (args : ∀ x ∈ words, CoreSyntax.Decode.operand x) : Ensures LocalOp (resolveOp p d words) := by
  unfold resolveOp
  repeat' first
    | simp only [pure_bind,bind_pure,Specialization.integer,Specialization.lane,Specialization.float,ordinary rows args]
    | split
    | exact ensures_throw _
  all_goals ordinaryResult

end ViveProofs.Execution.Specialization
