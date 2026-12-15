-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Transfer.Move
import Vive.Core.Reference.Library.Call

/-! Both initial cursors use the checked single-subtraction worker.
    The loop then advances physical indices without further calls. -/
namespace Vive.Core.Reference.Library.WordDeque.Transfer.Loop
open Vive.Core Reference Library WordDeque
def code (wrap : String) : List Instr :=
  [.step (.scap 5 0) 1 1,
   .step (.scap 6 2) 2 2,
   .step (.set 7 (.reg 1)) 3 3,
   .step (.set 8 (.reg 3)) 4 4,
   .step (.call wrap [] [7,5] []) 5 5,
   .step (.call wrap [] [8,6] []) 6 6,
   .step (.set 9 (.reg 4)) 7 7,
   .step (.set 10 (.lit 0)) 8 8,
   .step (.cmp .lt (.reg 10) (.reg 4)) 9 16,
   .step (.smove 0 (.reg 7) 2 (.reg 8)) 10 10,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 11 11,
   .step (.select .eq 7 (.reg 7) (.reg 5) (.lit 0) (.reg 7)) 12 12,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 13 13,
   .step (.select .eq 8 (.reg 8) (.reg 6) (.lit 0) (.reg 8)) 14 14,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 15 15,
   .jump 8,
   .ret true]
structure Kernel (p : Checked) (q : CheckedProc) where
  wrap : Library.Worker p (fun q => PLift (Wrap.Certificate q))
  body : Body q (code wrap.name) 6
def inspect? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Kernel p q) := do
  let wrap ← Library.Worker.find? p q 4 Wrap.certify?
  return ⟨wrap,(←body? q (code wrap.name) 6).down⟩

def bank (r : Run) (i : Nat) (src dst n : UInt64) : Slots :=
  r.slots (r.donor i).storage (r.dest i).image.storage ++
    #[word r.src.cap.toUInt64,word r.dst.cap.toUInt64,word src,word dst,word r.count.toUInt64,word n]
def state (r : Run) (i : Nat) := bank r i (r.from_ i).toUInt64 (r.to_ i).toUInt64 i.toUInt64

private theorem test (g : Kernel p q) (r : Run) (h : i≤r.count) :
    run p pol q m (n+1) 8 (state r i)=run p pol q m n (if i<r.count then 9 else 16) (state r i) := by
  have cmp : runOp pol (state r i) m (.cmp .lt (.reg 10) (.reg 4))=
      .ok ⟨decide (i<r.count),state r i,m⟩ := by
    change Except.ok (Effect.mk (IR.Cmp.lt.eval i.toUInt64 r.count.toUInt64) _ _)=_
    rw [cmp_lt (Nat.lt_of_le_of_lt h r.fits) r.fits]
  simpa only [decide_eq_true_eq] using step (g.body.site 8) cmp

theorem step_ (g : Kernel p q) (r : Run) (h : i<r.count) :
    run p pol q m (n+8) 8 (state r i)=run p pol q m n 8 (state r (i+1)) := by
  let b := g.body
  let f := bank r (i+1)
  let x := (r.from_ i).toUInt64
  let y := (r.to_ i).toUInt64
  let src := (r.from_ (i+1)).toUInt64
  let dst := (r.to_ (i+1)).toUInt64
  let z := i.toUInt64
  have move : runOp pol (state r i) m (.smove 0 (.reg 7) 2 (.reg 8))=.ok ⟨true,f x y z,m⟩ :=
    r.transfer h (by decide) (.inl rfl) (.inl rfl) rfl rfl
  have rd : runOp pol (f x y z) m (.bin .add 7 (.reg 7) (.lit 1))=.ok ⟨true,f (x+1) y z,m⟩ := rfl
  have from_ : runOp pol (f (x+1) y z) m (.select .eq 7 (.reg 7) (.reg 5) (.lit 0) (.reg 7))=
      .ok ⟨true,f src y z,m⟩ := by
    have low := Nat.lt_of_lt_of_le (r.source h) r.origin.bound
    exact RingAdvance.select (r.origin.inside (by omega)) low r.origin.word rfl rfl
  have wr : runOp pol (f src y z) m (.bin .add 8 (.reg 8) (.lit 1))=.ok ⟨true,f src (y+1) z,m⟩ := rfl
  have to_ : runOp pol (f src (y+1) z) m (.select .eq 8 (.reg 8) (.reg 6) (.lit 0) (.reg 8))=
      .ok ⟨true,f src dst z,m⟩ := by
    have low := r.space h
    exact RingAdvance.select (r.target.inside (by omega)) low r.target.word rfl rfl
  have inc : runOp pol (f src dst z) m (.bin .add 10 (.reg 10) (.lit 1))=
      .ok ⟨true,state r (i+1),m⟩ := by
    change Except.ok (Effect.mk true (f src dst (z+1)) m)=_
    rw [show z+1=(i+1).toUInt64 by simp [z]];rfl
  rw [show n+8=(n+7)+1 by omega,test g r (Nat.le_of_lt h),if_pos h]
  exact (step (b.site 9) move).trans ((step (b.site 10) rd).trans ((step (b.site 11) from_).trans
    ((step (b.site 12) wr).trans ((step (b.site 13) to_).trans ((step (b.site 14) inc).trans (jump (b.site 15)))))))

theorem loop (g : Kernel p q) (r : Run) (i : Nat) (h : i≤r.count) :
    Returns p pol (2+8*(r.count-i)) ⟨q,8,state r i⟩ m true r.output m := by
  by_cases live : i<r.count
  · have rest := loop (pol:=pol) (m:=m) g r (i+1) live
    rw [show 2+8*(r.count-i)=(2+8*(r.count-(i+1)))+8 by omega]
    exact rest.before (step_ g r live)
  · have done : i=r.count := by omega
    subst i
    simp only [Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    refine ⟨state r r.count,?_,?_⟩
    · change run p pol q m 2 8 (state r r.count) = _
      rw [test (n:=1) g r h,if_neg live]
      exact ret (g.body.site 16)
    · unfold state bank;rw [r.last,r.full];rfl
termination_by r.count-i
end Vive.Core.Reference.Library.WordDeque.Transfer.Loop
