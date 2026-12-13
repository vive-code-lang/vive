-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Loop

/-! Checked multiplication and allocation determine the complete
    refusal frame. Success yields whole rows, including when
    either extent is zero. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning
namespace Repeat

open Request
variable {r : Request} {p : Checked} {q : CheckedProc} (b : Shape q)
local notation "op" => runOp r.policy
local notation "go" => run p r.policy q
private theorem size : op r.initial r.mem (.len 3 0)=.ok ⟨true,measured r,r.mem⟩ := rfl
private theorem mulHi : op (measured r) r.mem (.bin .mulHi 5 (.reg 3) (.reg 1))=.ok ⟨true,product r,r.mem⟩ := rfl
private theorem ok_ : op (product r) r.mem (.cmp .eq (.reg 5) (.lit 0))=.ok ⟨decide r.fits_,product r,r.mem⟩ := by
  rw [←r.high_zero];rfl
private theorem mul : op (product r) r.mem (.bin .mul 4 (.reg 3) (.reg 1))=.ok ⟨true,r.beforeInit,r.mem⟩ := by
  unfold beforeInit
  rw [←r.multiply];rfl
private theorem alloc (h : r.fits_) : op r.beforeInit r.mem (.init 2 (.reg 4))=
    .ok ⟨r.ok,if r.ok then r.start else r.beforeInit,r.after⟩ := by
  have val : readArg r.beforeInit (.reg 4)=.ok r.total.toUInt64 := rfl
  have n : r.total.toUInt64.toNat=r.total := UInt64.toNat_ofNat_of_lt' h
  have req : Reference.request r.policy r.mem r.total=(r.ok,r.after) := by
    change _=r.result; simp [result,h]
  simp only [runOp,val,n,req,bind,Except.bind,pure,Except.pure]
  cases r.ok <;> rfl
private theorem stop (h : r.fits_) : op r.start r.after (.cmp .eq (.reg 4) (.lit 0))=.ok ⟨decide (r.total=0),r.start,r.after⟩ := by
  have eq : (r.total.toUInt64==0)=decide (r.total=0) := by
    apply Bool.eq_iff_iff.mpr
    simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' h]
  rw [←eq];rfl
include b
private theorem before :
    Machine.exec p r.policy (n+3) (Machine.frame q (r.args none)) [] r.mem=
      go r.mem n (if r.fits_ then 3 else 7) (product r) := by
  rw [Machine.frame,entry_vacant_locals b.vacant]
  change go r.mem (n+3) 0 r.initial=_
  rw [step (b.site 0) size,if_pos rfl,step (b.site 1) mulHi,if_pos rfl,step (b.site 2) ok_]
  simp
private theorem acquire (h : r.fits_) :
    Machine.exec p r.policy (n+5) (Machine.frame q (r.args none)) [] r.mem=
      go r.after n (if r.ok then 5 else 7) (if r.ok then r.start else r.beforeInit) := by
  rw [before b,if_pos h,step (b.site 3) mul,if_pos rfl,step (b.site 4) (alloc h)]
private theorem success (fit : r.fits_) :
    Returns p r.policy (7+6*r.work) ⟨q,5,r.start⟩ r.after true (r.args (some r.vector)) r.after := by
  have test := stop fit
  by_cases empty : r.total = 0
  · rw [decide_eq_true empty] at test
    have done : Returns p r.policy 1 ⟨q,9,r.start⟩ r.after true (r.args (some r.vector)) r.after := by
      refine ⟨_,ret (b.site 9),?_⟩; rw [r.empty empty];rfl
    exact ((done.before (step (b.site 8) test)).before (jump (b.site 5))).extend (by omega)
  · rw [decide_eq_false empty] at test
    have cmp : op r.start r.after (.cmp .eq (.reg 3) (.lit 1)) =
        .ok ⟨decide (r.width = 1),r.start,r.after⟩ := by
      have eq : (r.width.toUInt64 == 1) = decide (r.width = 1) := by
        apply Bool.eq_iff_iff.mpr
        simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' r.fits]
      rw [←eq]; rfl
    have dispatch : Returns p r.policy (5+6*r.work) ⟨q,10,r.start⟩ r.after true (r.args (some r.vector)) r.after := by
      by_cases one : r.width = 1
      · rw [decide_eq_true one] at cmp
        exact ((single (prev:=none) (k:=0) b one (Nat.zero_le _)).before (step (b.site 10) cmp)).extend (by
          rw [work,if_neg empty,if_pos one]
          simp only [Nat.sub_zero]
          omega)
      · rw [decide_eq_false one] at cmp
        exact ((multiple b fit empty).before (step (b.site 10) cmp)).extend (by simp [work,empty,one]; omega)
    exact ((dispatch.before (step (b.site 8) test)).before (jump (b.site 5))).extend (by omega)

def make : Adapter.Implementation Request.spec p q where
  cost := ⟨12,6⟩
  executes r := by
    change Returns p r.policy (12+6*r.work) (Machine.frame q (r.args none)) r.mem r.ok (r.args r.out) r.after
    by_cases h : r.fits_
    · cases receipt : r.ok
      · have trip := acquire (n:=1) (p:=p) b h
        simp only [receipt,Bool.false_eq_true,↓reduceIte] at trip
        have done : Returns p r.policy 1 ⟨q,7,r.beforeInit⟩ r.after false (r.args r.out) r.after := by
          refine ⟨_,ret (b.site 7),?_⟩; rw [out,receipt];rfl
        exact (done.before trip).extend (by omega)
      · have trip := acquire (n:=7+6*r.work) (p:=p) b h
        simp only [receipt,↓reduceIte] at trip
        rw [out,if_pos receipt]
        exact ((success b h).before trip).extend (by omega)
    · have eq : r.result=(false,r.mem) := if_neg h
      simp only [Request.ok,after,out,eq,Bool.false_eq_true,↓reduceIte]
      have done : Returns p r.policy 1 ⟨q,7,product r⟩ r.mem false (r.args none) r.mem := ⟨_,ret (b.site 7),rfl⟩
      have trip := before (n:=1) (r:=r) (p:=p) b
      rw [if_neg h] at trip
      exact (done.before trip).extend (by omega)
omit b

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Request.spec p q) := do
  let body ← body? q code 7
  return make body.down

end Repeat
end Cloning
end Vive.Core.Reference.Library.Collection
