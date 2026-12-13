-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Copy.Rows

/-! The length worker sums the rows and the intervening gaps
    before this choice between copying rows and repeating gaps. -/
namespace Vive.Core.Reference.Library.Collection.Joining.Copy

def initial (r : Request) (gap length n copies total : Option Value := none) : Slots :=
  #[some r.rows.value,some (Store.slice r.sep),none,gap,length,n,copies,total,none,none,none,none,none]
def sized (r : Request) := initial r (val (width r)) (val (size_ r))
def ready (r : Request) := slots r none none none
def onlyGaps (r : Request) := count r ≠ 0 ∧ size_ r = cost r
instance : Decidable (onlyGaps r) := inferInstanceAs (Decidable (_ ∧ _))
abbrev out (r : Request) := (r.spec true).out

variable {p : Checked} {q : CheckedProc} (b : Reader p q) {r : Request}
local notation "before" => r.rows.mem
local notation "op" => runOp (policy r)
local notation "go" => run p (policy r) q before
include b

theorem dispatch (fit : fits r) :
    ∃ n,n ≤ 5 ∧ go (fuel+n) 2 (sized r) = go fuel (if onlyGaps r then 7 else 10) (ready r) := by
  let t := initial r (val (width r)) (val (size_ r)) (val (count r))
  have length : op (sized r) before (.len 5 0) = .ok ⟨true,t,before⟩ := by
    unfold t count Rows.len
    rw [r.rows.count]
    rfl
  have empty : op t before (.cmp .eq (.reg 5) (.lit 0)) = .ok ⟨decide (count r=0),t,before⟩ := by
    rw [←equal r.rows.small (by decide : 0<2^64)]
    rfl
  by_cases h : count r = 0
  · have same : ready r = t := by simp only [ready,slots,if_pos h]; rfl
    have no : ¬onlyGaps r := fun e=>e.1 h
    rw [if_neg no,same]
    rw [decide_eq_true h] at empty
    exact ⟨2,by decide,(step (b.body.site 2) length).trans (step (b.body.site 3) empty)⟩
  · rw [decide_eq_false h] at empty
    let u := t.set! 6 (val (gaps r))
    have sub : op t before (.bin .sub 6 (.reg 5) (.lit 1)) = .ok ⟨true,u,before⟩ := by
      have eq : (gaps r).toUInt64 = (count r).toUInt64 - 1 := by
        rw [show count r = gaps r+1 by unfold gaps; omega]; simp
      unfold u val
      rw [eq]
      rfl
    have mul : op u before (.bin .mul 7 (.reg 6) (.reg 3)) = .ok ⟨true,ready r,before⟩ := by
      have eq : (cost r).toUInt64 = (gaps r).toUInt64*(width r).toUInt64 := by simp [cost]
      simp only [ready,slots,if_neg h,val,eq]
      rfl
    have test : op (ready r) before (.cmp .eq (.reg 4) (.reg 7)) = .ok ⟨decide (size_ r=cost r),ready r,before⟩ := by
      rw [←equal fit (fitsCost fit)]
      simp only [ready,slots,if_neg h]
      rfl
    refine ⟨5,by decide,?_⟩
    rw [step (b.body.site 2) length,if_pos rfl,step (b.body.site 3) empty,if_neg Bool.false_ne_true,
        step (b.body.site 4) sub,if_pos rfl,step (b.body.site 5) mul,if_pos rfl,step (b.body.site 6) test]
    simp [onlyGaps,h]

theorem allocate (fit : fits r) :
    Returns p (policy r) (5+11*count r) ⟨q,10,ready r⟩ before (r.ok true) (out r) (mem r) := by
  have cap : readArg (ready r) (.reg 4) = .ok (size_ r).toUInt64 := rfl
  have req : Reference.request (policy r) before (size_ r) = (r.ok true, mem r) := (if_pos fit : r.result true=_).symm
  have alloc : op (ready r) before (.init 2 (.reg 4)) =
      .ok ⟨r.ok true,if r.ok true then frame r else ready r,mem r⟩ := by
    simp only [runOp,cap,UInt64.toNat_ofNat_of_lt' fit,req,bind,Except.bind,pure,Except.pure]
    cases r.ok true <;> rfl
  cases h : r.ok true
  · simp only [h,Bool.false_eq_true,↓reduceIte] at alloc
    have refused : Returns p (policy r) 1 ⟨q,13,ready r⟩ (mem r) false (out r) (mem r) := by
      simp only [out,Request.spec,Request.call,h,Bool.false_eq_true,↓reduceIte]
      exact ⟨_,ret (b.body.site 13),rfl⟩
    exact (refused.before (step (b.body.site 10) alloc)).extend (by omega)
  · simp only [h,↓reduceIte] at alloc
    have eq : out r = output r := by simp [out,Request.spec,Request.call,h,output]
    rw [eq]
    exact (((RowsPath.run_ (r:=r) b).before (jump (b.body.site 11))).before (step (b.body.site 10) alloc)).extend (by omega)

end Vive.Core.Reference.Library.Collection.Joining.Copy
