-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Tail
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Inspect

namespace Vive.Core.Reference.Library.PackedKey.BytesMatch
open Machine
variable {p : Checked} {q : CheckedProc}
  (c : Body q code 39) (x : Input) (fit : x.fits)
include c fit

private theorem more (i : Nat) (h : i<x.r.group) (agrees : x.agrees i) (k : Stroke)
    (next : x.agrees (i+1) → ∀ k,goal p x n ⟨q,8,row x (i+1) k⟩) :
    goal p x (n+10) ⟨q,8,row x i k⟩ := by
  let idx := {k with prev:=word i.toUInt64}
  let pos := {idx with offset:=word (8*i).toUInt64}
  let val := {pos with value:=word (x.r.packet i)}
  let f := row x i k
  let g := row x i idx
  let t := row x i pos
  have cmp : IR.Cmp.lt.eval i.toUInt64 x.r.group.toUInt64=true := by
    rw [cmp_lt (Nat.lt_trans h x.r.small) x.r.small,decide_eq_true h]
  have guard_ : runOp x.r.policy f x.r.mem (.cmp .lt (.reg 9) (.reg 5))=.ok ⟨true,f,x.r.mem⟩ := by rw [←cmp];rfl
  have copy : runOp x.r.policy f x.r.mem (.set 8 (.reg 9))=.ok ⟨true,g,x.r.mem⟩ := rfl
  have at_ : runOp x.r.policy g x.r.mem (.bin .mul 11 (.reg 9) (.lit 8))=.ok ⟨true,t,x.r.mem⟩ := by
    unfold t pos;rw [←Query.stride];rfl
  have get : runOp x.r.policy t x.r.mem (.byteLoad 10 1 (.reg 11) .u64be)=.ok ⟨true,row x i val,x.r.mem⟩ :=
    x.r.load i h t rfl rfl
  have rest := inspect c x i val fit agrees next (Nat.lt_of_lt_of_le h x.r.complete) rfl
  exact Returns.before rest ((step (c.site 8) guard_).trans ((step (c.site 9) copy).trans
    ((step (c.site 10) at_).trans (step (c.site 11) get))))

theorem loop (left : Nat) (h : i+left=x.r.group) (agrees : x.agrees i) (k : Stroke) :
    goal p x (37+10*left) ⟨q,8,row x i k⟩ := by
  induction left generalizing i k with
  | zero =>
    simp only [Nat.add_zero] at h
    subst i
    let f := row x x.r.group k
    have cmp : IR.Cmp.lt.eval x.r.group.toUInt64 x.r.group.toUInt64=false := by
      rw [cmp_lt x.r.small x.r.small,decide_eq_false (Nat.lt_irrefl _)]
    have guard_ : runOp x.r.policy f x.r.mem (.cmp .lt (.reg 9) (.reg 5))=.ok ⟨false,f,x.r.mem⟩ := by rw [←cmp];rfl
    exact Returns.before (tail (p:=p) x k c fit agrees) (step (c.site 8) guard_)
  | succ left ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact more c x fit i (by omega) agrees k (ih (by omega))

end Vive.Core.Reference.Library.PackedKey.BytesMatch
