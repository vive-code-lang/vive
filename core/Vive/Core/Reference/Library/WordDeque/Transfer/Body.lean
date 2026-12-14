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
   .step (.cmp .lt (.lit 0) (.reg 4)) 8 15,
   .step (.smove 0 (.reg 7) 2 (.reg 8)) 9 9,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 10 10,
   .step (.select .eq 7 (.reg 7) (.reg 5) (.lit 0) (.reg 7)) 11 11,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 12 12,
   .step (.select .eq 8 (.reg 8) (.reg 6) (.lit 0) (.reg 8)) 13 13,
   .step (.bin .sub 9 (.reg 9) (.lit 1)) 14 14,
   .step (.cmp .eq (.reg 9) (.lit 0)) 15 8,
   .ret true]
structure Kernel (p : Checked) (q : CheckedProc) where
  wrap : Library.Worker p (fun q => PLift (Wrap.Certificate q))
  body : Body q (code wrap.name) 5
def inspect? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Kernel p q) := do
  let wrap ← Library.Worker.find? p q 4 Wrap.certify?
  return ⟨wrap,(←body? q (code wrap.name) 5).down⟩

def bank (r : Run) (i : Nat) (src dst n : UInt64) : Slots :=
  r.slots (r.donor i).storage (r.dest i).image.storage ++
    #[word r.src.cap.toUInt64,word r.dst.cap.toUInt64,word src,word dst,word n]
def state (r : Run) (i : Nat) := bank r i (r.from_ i).toUInt64 (r.to_ i).toUInt64 (r.count-i).toUInt64
def pc (r : Run) (i : Nat) := if i=r.count then 15 else 8

theorem step_ (g : Kernel p q) (r : Run) (h : i<r.count) :
    run p pol q m (n+7) 8 (state r i)=run p pol q m n (pc r (i+1)) (state r (i+1)) := by
  let b := g.body
  let f := bank r (i+1)
  let x := (r.from_ i).toUInt64
  let y := (r.to_ i).toUInt64
  let src := (r.from_ (i+1)).toUInt64
  let dst := (r.to_ (i+1)).toUInt64
  let z := (r.count-i).toUInt64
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
  have dec : runOp pol (f src dst z) m (.bin .sub 9 (.reg 9) (.lit 1))=
      .ok ⟨true,state r (i+1),m⟩ := by
    change Except.ok (Effect.mk true (f src dst (z-1)) m)=_
    have sub : z-1=(r.count-(i+1)).toUInt64 := by unfold z;rw [show r.count-i=r.count-(i+1)+1 by omega];simp
    rw [sub];rfl
  have end_ : runOp pol (state r (i+1)) m (.cmp .eq (.reg 9) (.lit 0))=
      .ok ⟨decide (i+1=r.count),state r (i+1),m⟩ := by
    change Except.ok (Effect.mk (IR.Cmp.eq.eval (r.count-(i+1)).toUInt64 0) _ _)=_
    have fit := r.fits
    rw [isZero (by omega)]; simp only [show (r.count-(i+1)=0)=(i+1=r.count) from propext (by omega)]
  have jump_ : run p pol q m (n+1) 14 (state r (i+1))=run p pol q m n (pc r (i+1)) (state r (i+1)) := by
    simpa only [pc,decide_eq_true_eq] using step (b.site 14) end_
  exact (step (b.site 8) move).trans ((step (b.site 9) rd).trans ((step (b.site 10) from_).trans
    ((step (b.site 11) wr).trans ((step (b.site 12) to_).trans ((step (b.site 13) dec).trans jump_)))))

theorem loop (g : Kernel p q) (r : Run) (i : Nat) (h : i≤r.count) :
    Returns p pol (1+7*(r.count-i)) ⟨q,pc r i,state r i⟩ m true r.output m := by
  by_cases done : i=r.count
  · subst i
    simp only [Nat.sub_self,Nat.mul_zero,Nat.add_zero,pc,↓reduceIte]
    refine ⟨state r r.count,ret (g.body.site 15),?_⟩
    unfold state bank;rw [r.last,r.full];rfl
  · have live : i<r.count := by omega
    have rest := loop (pol:=pol) (m:=m) g r (i+1) live
    rw [show 1+7*(r.count-i)=(1+7*(r.count-(i+1)))+7 by omega,pc,if_neg done]
    exact rest.before (step_ g r live)
termination_by r.count-i
end Vive.Core.Reference.Library.WordDeque.Transfer.Loop
