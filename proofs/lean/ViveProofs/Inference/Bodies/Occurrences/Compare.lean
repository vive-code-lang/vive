-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Receipt

/-! The operand observations in two derivations of a source
    fragment have the same length. When the enclosing
    contract and operands agree, they write the same chart. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

structure Compared (required : Prop) (x y : Receipt) : Prop where
  size : x.operands.length = y.operands.length
  same : required → x.operands = y.operands → x = y

theorem Compared.refl (x : Receipt) : Compared need_ x x := ⟨rfl,fun _ _ => rfl⟩

theorem Compared.guard (h : Compared p x y) (k : q → p) : Compared q x y :=
  ⟨h.size,fun good eq => h.same (k good) eq⟩

theorem Compared.then (h : Compared p a b) (k : Compared p c d) : Compared p (a ++ c) (b ++ d) := by
  refine ⟨by simp [h.size,k.size],?_⟩
  intro enabled eq
  rw [h.same enabled (List.append_inj_left eq h.size),k.same enabled (List.append_inj_right eq h.size)]

theorem Compared.tail (h : Compared p a b) (size : c.operands.length = d.operands.length)
    (forced : g → c.operands = d.operands → p ∧ c = d) : Compared g (a ++ c) (b ++ d) := by
  refine ⟨by simp [h.size,size],?_⟩
  intro good eq
  obtain ⟨v,w⟩ := forced good (List.append_inj_right eq h.size)
  rw [h.same v (List.append_inj_left eq h.size),w]

theorem Compared.single {f : Ty → Receipt} (h : Compared (t = u) a b)
    (read : ∀ v, (f v).operands = [v]) : Compared True (a ++ f t) (b ++ f u) := by
  apply h.tail
  · simp [read]
  · intro _ eq
    have w : t = u := by simpa [read] using eq
    exact ⟨w,congrArg f w⟩

theorem Compared.binary {op : Token} (h : Compared (x = y) a b)
    (hx : logic op → x = boolTy) (hy : logic op → y = boolTy) :
    Compared (t = u) (a ++ binaryTail op x t) (b ++ binaryTail op y u) := by
  apply h.tail
  · unfold binaryTail
    split <;> simp [record,skip,demand]
    split <;> rfl
  · rintro rfl eq
    have val : x = y := by
      by_cases g : logic op = true
      · exact (hx g).trans (hy g).symm
      have ty := congrArg List.head? eq
      simpa [binaryTail,record,demand,g] using ty
    exact ⟨val,by rw [val]⟩

end ViveProofs.Inference.Bodies.Occurrences
