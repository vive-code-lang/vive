-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.From.Tail

namespace Vive.Core.Reference.Library.PackedKey.From
open Machine
variable {p : Checked} {q : CheckedProc} (c : Body q (code name) 37) (x : Live)
include c

private theorem more (i : Nat) (h : i<x.part.group) (k : Stroke)
    (next : ∀ k,goal p x n ⟨q,7,row x (i+1) (x.carry (i+1)) k⟩) :
    goal p x (n+7) ⟨q,7,row x i (x.carry i) k⟩ := by
  let r := x.part
  let a := {k with prev:=word i.toUInt64}
  let b := {a with start:=word (8*i).toUInt64}
  let z := {b with pkt:=word (r.packet i)}
  let f (v : Stroke) := row x i (x.carry i) v
  let g := row x i (x.carry (i+1)) z
  let t := row x (i+1) (x.carry (i+1)) z
  have cmp : IR.Cmp.lt.eval i.toUInt64 x.part.group.toUInt64=true := by
    rw [cmp_lt (Nat.lt_trans h x.part.small) x.part.small,decide_eq_true h]
  have guard_ : runOp r.policy (f k) r.mem (.cmp .lt (.reg 10) (.reg 6))=.ok ⟨true,f k,r.mem⟩ := by
    rw [←cmp];rfl
  have copy : runOp r.policy (f k) r.mem (.set 9 (.reg 10))=.ok ⟨true,f a,r.mem⟩ := rfl
  have at_ : runOp r.policy (f a) r.mem (.bin .mul 12 (.reg 10) (.lit 8))=.ok ⟨true,f b,r.mem⟩ := by
    unfold b;rw [←Query.stride];rfl
  have get : runOp r.policy (f b) r.mem (.byteLoad 11 4 (.reg 12) .u64be)=.ok ⟨true,f z,r.mem⟩ :=
    r.load i h (f b) rfl rfl
  have put : runOp r.policy (f z) r.mem (.store 39 (.reg 10) (.reg 11))=.ok ⟨true,g,r.mem⟩ :=
    r.store x.owner (Nat.lt_of_lt_of_le h x.part.complete) (f z) rfl rfl rfl
  have inc : runOp r.policy g r.mem (.bin .add 10 (.reg 10) (.lit 1))=.ok ⟨true,t,r.mem⟩ := by
    unfold t row;rw [show (i+1).toUInt64=i.toUInt64+1 from UInt64.ofNat_add ..];rfl
  exact Returns.before (next z) ((step (c.site 7) guard_).trans ((step (c.site 8) copy).trans
    ((step (c.site 9) at_).trans ((step (c.site 10) get).trans ((step (c.site 11) put).trans
    ((step (c.site 12) inc).trans (jump (c.site 13))))))))

theorem loop (left : Nat) (h : i+left=x.part.group) (k : Stroke) :
    goal p x (35+7*left) ⟨q,7,row x i (x.carry i) k⟩ := by
  induction left generalizing i k with
  | zero =>
    simp only [Nat.add_zero] at h
    subst i
    let f := row x x.part.group (x.carry x.part.group) k
    have cmp : IR.Cmp.lt.eval x.part.group.toUInt64 x.part.group.toUInt64=false := by
      rw [cmp_lt x.part.small x.part.small,decide_eq_false (Nat.lt_irrefl _)]
    have test : runOp x.part.policy f x.part.mem (.cmp .lt (.reg 10) (.reg 6))=.ok ⟨false,f,x.part.mem⟩ := by
      rw [←cmp];rfl
    exact Returns.before (tail (p:=p) c x k) (step (c.site 7) test)
  | succ left ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact more c x i (by omega) k (ih (by omega))

end Vive.Core.Reference.Library.PackedKey.From
