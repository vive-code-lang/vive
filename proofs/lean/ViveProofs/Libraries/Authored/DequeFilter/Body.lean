-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeFilter.Frame
import Vive.Core.Reference.Library.Body

/-! One trip around the checked close loop moves the next resident
    to the first vacancy. Neither physical index may pass the end
    of storage, even when the capacity is not a power of two. -/
namespace ViveProofs.Libraries.Authored.DequeFilter.Loop
open Vive.Core Reference Library
def code : List Instr :=
  [.step (.unpack 0 [2,3,4,5,6]) 1 1,
   .step (.scap 7 2) 2 2,
   .step (.cmp .eq (.reg 4) (.reg 5)) 3 4,
   .step (.set 6 (.lit 0)) 4 4,
   .step (.cmp .eq (.reg 6) (.lit 0)) 12 5,
   .step (.smove 2 (.reg 4) 2 (.reg 5)) 6 14,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 7 7,
   .step (.select .eq 4 (.reg 4) (.reg 7) (.lit 0) (.reg 4)) 8 8,
   .step (.bin .add 5 (.reg 5) (.lit 1)) 9 9,
   .step (.select .eq 5 (.reg 5) (.reg 7) (.lit 0) (.reg 5)) 10 10,
   .step (.bin .sub 6 (.reg 6) (.lit 1)) 11 11,
   .jump 4,
   .step (.pack 1 [2,3]) 13 13,
   .ret true,
   .step (.pack 0 [2,3,4,5,6]) 15 15,
   .ret false]
abbrev Kernel q := Body q code 6
abbrev val := Collection.Ring.val
def bank (s : Scan) (rep : Value) (i j n : UInt64) : Slots :=
  #[none,none,some rep,some (val s.ring.head),some (.word i),some (.word j),some (.word n),some (val s.ring.cap)]
def state (s : Scan) (left : Nat) := bank s s.table s.src.toUInt64 s.dst.toUInt64 left.toUInt64

theorem compare {a b : Nat} (ha : a<2^64) (hb : b<2^64) :
    IR.Cmp.eq.eval a.toUInt64 b.toUInt64 = decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' ha,UInt64.toNat_ofNat_of_lt' hb]

private theorem wrap (s : Scan) (a : i < s.ring.len)
    (x : readArg f (.reg k)=.ok ((s.ring.bucket i).toUInt64+1))
    (n : readArg f (.reg 7)=.ok s.ring.cap.toUInt64) :
    runOp pol f m (.select .eq k (.reg k) (.reg 7) (.lit 0) (.reg k))=
      .ok ⟨true,f.set! k (some (val (s.ring.bucket (i+1)))),m⟩ := by
  have h := s.valid.inside a
  have bound := s.valid.fits.1
  have plus : (s.ring.bucket i).toUInt64+1=(s.ring.bucket i+1).toUInt64 := by simp
  have choice := compare (a:=s.ring.bucket i+1) (by omega) bound
  rw [←Scan.follows s.toRequest a]
  simp only [runOp,x,n,bind,Except.bind,plus,choice,decide_eq_true_eq,Cycle.next]
  by_cases last : s.ring.bucket i+1=s.ring.cap
  · rw [if_pos last,if_pos last];rfl
  · rw [if_neg last,if_neg last,x,plus];rfl

private theorem transfer (s : Scan) (v : s.Valid) (a : s.active) (g : s.gap) :
    runOp pol (state s s.left) m (.smove 2 (.reg 4) 2 (.reg 5)) =
      .ok ⟨true,bank s s.keep.table s.src.toUInt64 s.dst.toUInt64 s.left.toUInt64,m⟩ := by
  let f := state s s.left
  have old : readIndexed f 2=.ok (s.count,s.cells) := rfl
  have src : readArg f (.reg 4)=.ok s.src.toUInt64 := rfl
  have dst : readArg f (.reg 5)=.ok s.dst.toUInt64 := rfl
  have from_ : s.src.toUInt64.toNat=s.src := UInt64.toNat_ofNat_of_lt' (Scan.bounded _ v.bound)
  have to_ : s.dst.toUInt64.toNat=s.dst := UInt64.toNat_ofNat_of_lt' (Scan.bounded _ (Nat.le_trans v.order v.bound))
  change runOp _ f _ _=_
  simp only [runOp,old,src,dst,bind,Except.bind,from_,to_,v.live a,v.vacant g,Option.join,
    Scan.table,Scan.result,Collection.Ring.Data.storage,s.keeps_count a];rfl

theorem round (b : Kernel q) (s : Scan) (v : s.Valid) (a : s.active) (g : s.gap) :
    run p pol q m (n+8) 4 (state s s.left) = run p pol q m n 4 (state s.keep s.keep.left) := by
  let i := s.src.toUInt64
  let j := s.dst.toUInt64
  let z := s.left.toUInt64
  let from_ := (s.ring.bucket (s.seen+1)).toUInt64
  let to_ := (s.ring.bucket (s.written+1)).toUInt64
  let f := bank s s.keep.table
  have test : runOp pol (state s s.left) m (.cmp .eq (.reg 6) (.lit 0))=.ok ⟨false,state s s.left,m⟩ := by
    change Except.ok (Effect.mk (IR.Cmp.eq.eval s.left.toUInt64 (0:Nat).toUInt64) _ _)=_
    have fit := s.valid.fits.2.2
    rw [compare (by unfold Scan.left;omega) (by decide)]
    simp [show s.left ≠ 0 by unfold Scan.left Scan.active at *;omega]
  have rd : runOp pol (f i j z) m (.bin .add 4 (.reg 4) (.lit 1))=.ok ⟨true,f (i+1) j z,m⟩ := rfl
  have r : runOp pol (f (i+1) j z) m (.select .eq 4 (.reg 4) (.reg 7) (.lit 0) (.reg 4))=
      .ok ⟨true,f from_ j z,m⟩ := wrap s a rfl rfl
  have wr : runOp pol (f from_ j z) m (.bin .add 5 (.reg 5) (.lit 1))=.ok ⟨true,f from_ (j+1) z,m⟩ := rfl
  have w : runOp pol (f from_ (j+1) z) m (.select .eq 5 (.reg 5) (.reg 7) (.lit 0) (.reg 5))=
      .ok ⟨true,f from_ to_ z,m⟩ := wrap s (Nat.lt_trans g a) rfl rfl
  have count : runOp pol (f from_ to_ z) m (.bin .sub 6 (.reg 6) (.lit 1))=
      .ok ⟨true,state s.keep s.keep.left,m⟩ := by
    change Except.ok (Effect.mk true (f from_ to_ (s.left.toUInt64-1)) m)=_
    have sub : s.left.toUInt64 - 1 = s.keep.left.toUInt64 := by rw [←s.shorter a];simp
    rw [sub,state,Scan.dst,Scan.keep_written];rfl
  exact (step (b.site 4) test).trans ((step (b.site 5) (transfer s v a g)).trans
    ((step (b.site 6) rd).trans ((step (b.site 7) r).trans ((step (b.site 8) wr).trans
    ((step (b.site 9) w).trans ((step (b.site 10) count).trans (jump (b.site 11))))))))

end ViveProofs.Libraries.Authored.DequeFilter.Loop
