-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Language

/-! Every typing of a fixed lexical expression has
    the same number of conversion suggestions and
    operand requirements. Their types can vary. -/
namespace ViveProofs.Inference.Bodies.Conversions.Permutation
open Vive.Surface Vive.Surface.Elaboration Unification

private theorem unary (h : unaryRule op a p t r xs) (k : unaryRule op a p' u s ys) : xs.length = ys.length := by
  unfold unaryRule at h k
  split at h <;> rename_i op_ <;> simp [op_] at k
  · rw [h.2.2,k.2.2]
  · rw [h.2,k.2];rfl

private theorem binary (h : binaryRule op p (a,b) r xs) (k : binaryRule op p' (c,d) s ys) : xs.length = ys.length := by
  rw [h.2.2,k.2.2]
  split <;> rfl

private theorem predicate (h : Predicates.rule op p (a,b) r xs) (k : Predicates.rule op p' (c,d) s ys) : xs.length = ys.length := by
  unfold Predicates.rule at h k
  split at h <;> rename_i op_ <;> simp [op_] at k
  · rw [h.2.2.2,k.2.2.2]
  · rw [h.2.2,k.2.2];rfl

theorem array_size {α : Type} [SizeOf α] (xs : Array α) : sizeOf xs = 1 + sizeOf xs.toList := by cases xs; rfl

mutual
  theorem value (h : Value dest p w e t hs xs) (k : Value dest p' v e u ks ys) : hs.length = ks.length ∧ xs.length = ys.length :=
    match h with
    | .literal | .boolean | .local _ => by cases k; exact ⟨rfl,rfl⟩
    | .unary _ a f => by
      cases k with
      | unary _ b g => have ⟨l,r⟩ := value a b; simp [l,r,unary f g]
    | .binary op a b f => by
      cases k with
      | predicate bad _ _ _ => exact (Predicates.only bad op).elim
      | binary _ c d g =>
        have ⟨l,r⟩ := value a c
        have ⟨i,j⟩ := value b d
        simp [l,r,i,j,binary f g]
    | .predicate op a b f => by
      cases k with
      | binary bad _ _ _ => exact (Predicates.only op bad).elim
      | predicate _ c d g =>
        have ⟨l,r⟩ := value a c
        have ⟨i,j⟩ := value b d
        simp [l,r,i,j,predicate f g]
    | .call ord _ args => by
      cases k with
      | convert bad _ => cases ord.symm.trans bad
      | call _ _ more => exact args_size args more
    | .convert head arg => by
      cases k with
      | call bad _ _ => cases head.symm.trans bad
      | convert _ more => have ⟨l,r⟩ := value arg more; simp [l,r]
  termination_by sizeOf e
  decreasing_by all_goals simp_wf; first | omega | (rw [array_size]; omega)

  theorem args_size (h : Arguments dest p w es ts hs xs) (k : Arguments dest p' v es us ks ys) :
      hs.length = ks.length ∧ xs.length = ys.length :=
    match h with
    | .nil => by cases k; exact ⟨rfl,rfl⟩
    | .cons a as => by
      cases k with
      | cons b bs =>
        have ⟨l,r⟩ := value a b
        have ⟨i,j⟩ := args_size as bs
        simp [l,r,i,j]
  termination_by sizeOf es
end

end ViveProofs.Inference.Bodies.Conversions.Permutation
