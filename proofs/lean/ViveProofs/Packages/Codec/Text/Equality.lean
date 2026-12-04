-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.FromToJson

/-! Structural equality on serializer output. The compared object
    trees come from the same writer, so agreement includes tree shape. -/
namespace ViveProofs.Packages.Codec.Text.Json
open Lean (Json RBNode RBColor)

private abbrev Obj := RBNode String (fun _ => Json)
private def colors (a b : RBColor) : Decidable (a=b) := by
  cases a <;> cases b <;> first | exact .isTrue rfl | apply isFalse; intro eq; contradiction

private theorem itemSize (v : Array Json) : sizeOf v.toList < sizeOf (Json.arr v) := by cases v; simp; omega

mutual
  def equal (a b : Json) : Decidable (a=b) := by
    cases a <;> cases b
    all_goals try {apply isFalse; intro eq; contradiction}
    case null.null => exact isTrue rfl
    case bool.bool x y => exact decidable_of_iff (x=y) (by simp)
    case str.str x y => exact decidable_of_iff (x=y) (by simp)
    case num.num x y => exact decidable_of_iff (x=y) (by simp)
    case arr.arr x y =>
      letI := items x.toList y.toList
      exact decidable_of_iff (x.toList=y.toList) (by simp)
    case obj.obj x y =>
      letI := nodes x y
      exact decidable_of_iff (x=y) (by simp)
  termination_by sizeOf a
  decreasing_by all_goals first | exact itemSize _ | simp

  private def items (a b : List Json) : Decidable (a=b) := by
    cases a <;> cases b
    all_goals try {apply isFalse; intro eq; contradiction}
    case nil.nil => exact isTrue rfl
    case cons.cons x xs y ys =>
      letI := equal x y
      if h : x=y then
        letI := items xs ys
        exact decidable_of_iff (xs=ys) (by simp [h])
      else
        exact isFalse (fun eq => h (List.cons.inj eq).1)
  termination_by sizeOf a
  decreasing_by all_goals simp <;> omega

  private def nodes (a b : Obj) : Decidable (a=b) := by
    cases a <;> cases b
    all_goals try {apply isFalse; intro eq; contradiction}
    case leaf.leaf => exact isTrue rfl
    case node.node c l k v r d m t w s =>
      letI := colors c d
      letI := nodes l m
      letI := equal v w
      letI := nodes r s
      exact decidable_of_iff (c=d ∧ l=m ∧ k=t ∧ v=w ∧ r=s) (by simp)
  termination_by sizeOf a
  decreasing_by all_goals simp <;> omega
end

end ViveProofs.Packages.Codec.Text.Json
