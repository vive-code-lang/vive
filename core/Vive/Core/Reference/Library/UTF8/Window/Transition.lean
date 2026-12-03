-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Step

/-! The continuation of a probe either returns the prefix and
    its optional error, or shifts the packet and resumes with
    fewer remaining bytes. Crossing the lookahead boundary is
    distinct from truncation at the actual end of the view. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter
inductive Transition where
  | final (used : Term) (err : Option Nat)
  | again (used limit bits : Term)

def done (n : Term) (error : Option Nat := none) : Tree Transition := .leaf (.final n error)
def shift (q : Term) := data <<< (q <<< 3)
def proceed : Move → Tree Transition
  | .done => done used
  | .full => done (imm 8)
  | .bad k => if k=0 then .branch (lt stop room) (done used) (done used (some 0)) else done used (some k)
  | .skip n =>
    let p := used+n
    .branch (eq p stop) (done p) (.leaf (.again p stop (shift n)))
def loop := body.bind proceed

def assumed (first : Bool) (x : Current) : Transition → Prop
  | .final u e => x.result = ⟨(val x u).toNat,e⟩
  | .again p l b => ∃ y : Current, y.p=x.p ∧ y.result=x.result ∧ y.used.toUInt64 = val x p ∧
      y.p.limit.toUInt64 = val x l ∧ y.w = val x b ∧ y.left < x.left+(if first then 1 else 0)

theorem past (x : Current) : truth x (lt stop room) ↔ x.more := by rw [lt_,stop_]; rfl
private theorem add (x : Current) (n : Term) (h : (val x n).toNat ≤ x.left) :
    (val x (used+n)).toNat = x.used+(val x n).toNat := by
  have fit := x.sum
  have small := x.p.le
  have result : val x (used+n) = (val x used)+(val x n) := Formula.eval_add ..
  rw [result,UInt64.toNat_add,used_,Nat.mod_eq_of_lt (by omega)]

private theorem shift_ (x : Current) (n : Term) (lt : (val x n).toNat<8) :
    val x (shift n) = Bytes.Lanes.forward x.w (val x n).toNat := by
  have e : ∀ i : Fin 8, IR.Bin.shl.eval i.val.toUInt64 3 % 64 = (Endian.bits i.val).toUInt64 := by decide
  have eq := e ⟨_,lt⟩
  have num : (val x n).toNat.toUInt64 = val x n := UInt64.ofNat_toNat
  dsimp only at eq; rw [num] at eq
  have val_ : val x (shift n) = x.w <<< (IR.Bin.shl.eval (val x n) 3 % 64) := by
    unfold shift val; simp only [Formula.eval_shl]; rfl
  rw [val_,eq]; rfl

private theorem skip (x : Current) (a : Term) (c : Sound x (.skip a)) : assumed false x (read x (proceed (.skip a))) := by
  obtain ⟨positive,le,clean⟩ := c
  have val_ := add x a le
  have balance := x.sum
  let k := (val x a).toNat
  have test : truth x (eq (used+a) stop) ↔ k=x.left := by rw [eq_,val_,stop_]; omega
  simp only [proceed,branch,done,leaf,test]
  by_cases z : k=x.left
  · rw [if_pos z,assumed,val_]
    change x.result = valid (x.used+k)
    rw [z]; exact x.atEnd (z ▸ clean)
  rw [if_neg z]
  have lt : k < 8 := by have := x.length; omega
  let y := x.next k le #[]
  refine ⟨y,rfl,x.advanced le clean _,?_,rfl,(shift_ x _ lt).symm,?_⟩
  · change (x.used+k).toUInt64=_
    rw [←val_]; exact UInt64.ofNat_toNat
  · change x.p.limit-(x.used+k)<x.left; omega

private theorem finish (x : Current) (ok : Sound x m) : assumed false x (read x (proceed m)) := by
  cases m with
  | done =>
    change x.left=0 at ok
    have v := x.atEnd (by rw [ok]; exact .empty _)
    simp only [proceed,done,leaf,assumed,used_]; rw [v,ok]; rfl
  | full =>
    obtain ⟨room,h⟩ := ok
    have v := x.atEnd (by rw [room]; exact h)
    have used : x.used=0 := by have := x.p.le; have := x.sum; omega
    change x.result = valid 8
    rw [v,used,room]
  | bad k =>
    have status := x.faulty ok.1 ok.2
    unfold proceed
    by_cases valid_ : k=0
    · subst k; simp only [↓reduceIte,branch,past,done,leaf]
      by_cases more : x.more <;> simp [assumed,more,used_,status,valid]
    · simp [assumed,valid_,status,used_,done]
  | skip a => exact skip x a ok

theorem iteration (x : Current) : assumed false x (read x loop) := by
  rw [loop,bind]; exact finish x (step x)

end Vive.Core.Reference.Library.UTF8.Window
