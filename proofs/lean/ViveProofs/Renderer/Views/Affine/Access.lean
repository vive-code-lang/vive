-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Affine.Bounds
import ViveProofs.Renderer.Views.Affine.Narrow
import ViveProofs.Renderer.Views.Packed.Guards

/-! Restore each eliminated byte or packed-field bound in its
    original short-circuit expression. Any remaining value check
    still branches to its original refusal destination. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine
variable {get : C.Scalar.Lookup}

private theorem keepRight (lhs : Renderer.Test get a true) :
    C.Views.test get (.andAlso a b) = C.Views.test get b := by
  simp only [C.Views.test,C.Scalar.Expr.eval,lhs]
  cases b.eval get <;> simp [C.Scalar.truth]
  split <;> simp_all

private theorem visitRight (lhs : Renderer.Test get a false) :
    C.Views.test get (.orElse a b) = C.Views.test get b := by
  simp only [C.Views.test,C.Scalar.Expr.eval,lhs]
  cases b.eval get <;> simp [C.Scalar.truth]
  split <;> simp_all

private theorem matchByte {t u : Transfer} (ops : t.toOperands = u.toOperands)
    (dest : t.success = u.success) (refuses : a.isSome → t.failure = u.failure)
    (guard_ : removedByte a t b) (low : Renderer.Test (lookup vars s) (checkedByte t) true) :
    access vars a t s m = access vars b u s m := by
  cases t; cases u; cases ops; cases dest
  unfold removedByte at guard_
  cases guard_
  cases a
  · simp [access,enabled,condition low]
  · cases refuses rfl
    simp [access,enabled,keepRight low]

private theorem matchField (q : removedField t opt)
    (low : Renderer.Test get (checkedField t) false) :
    C.Views.Packed.failure t.refusal get = C.Views.Packed.failure opt get := by
  cases opt with
  | none => contradiction
  | some pair =>
    obtain ⟨c,d⟩ := pair
    obtain ⟨rfl,comp⟩ := q
    cases h : t.refusal
    · simp [C.Views.Packed.failure,condition low]
    · rename_i pair
      obtain ⟨b,f⟩ := pair
      have eq : f=d := by simpa [h] using comp
      simp [C.Views.Packed.failure,eq,visitRight low]

private theorem matchPacked {t u : C.Views.Packed}
    (dest : u = {t with refusal := u.refusal}) (guard_ : removedField t u.refusal)
    (pos : Workers.WordVal (lookup vars s) t.index x)
    (size_ : Workers.WordVal (lookup vars s) (extentExpr t.view) len)
    (low : x.toNat + t.layout.bytes ≤ len.toNat) :
    packed host vars s m t = packed host vars s m u := by
  generalize u.refusal = opt at dest guard_
  subst u
  have eq (val : Option UInt64) := Packed.indexed (k:=0) (x:=x) (val:=val) (l:=t.layout) size_
  have skip (val : Option UInt64) : Renderer.Test (C.Views.Packed.locals (lookup vars s) x val) (checkedField t) false := by
    have a := eq val
    rw [show decide (len.toNat < x.toNat + t.layout.bytes) = false by simp [Nat.not_lt.mpr low]] at a
    exact a
  unfold packed
  simp only [integer pos,Option.bind_eq_bind,Option.some_bind]
  simp only [←matchField guard_ (skip _)]
  rfl

theorem similar_ok (ok : Active g vars base count) (stable : Stable g vars base s)
    (run : i.toNat < count.toNat) (vals : Holds env base s i) (eq : Similar g vars env a b) :
    a.eval vars s m host = b.eval vars s m host := by
  rcases eq with rfl|q
  · rfl
  unfold relaxed at q
  split at q
  · obtain ⟨rfl,rfl,c⟩ := q
    exact pair c
  · rename_i a t b u
    obtain ⟨args,dest,no,lhs,cover⟩ := q
    obtain ⟨x,len,pos,extent_,le⟩ := fit ok stable run vals cover
    have cmp := (asWord pos).lt (asWord extent_)
    have low : x<len := UInt64.lt_iff_toNat_lt.mpr (by omega)
    simp only [low,decide_true] at cmp
    simp only [Block.eval,matchByte args dest no lhs cmp]
  · obtain ⟨dest,guard_,cover⟩ := q
    obtain ⟨x,len,pos,extent_,le⟩ := fit ok stable run vals cover
    simp only [Block.eval,matchPacked dest guard_ pos extent_ le]
  · contradiction

end ViveProofs.Renderer.Views.Affine
