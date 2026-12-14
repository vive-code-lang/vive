-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Algebra.Cursor

/-! Each unsuccessful visit advances over at least one physical slot.
    A single switch may follow exhaustion. Both preserve the pending list. -/
namespace Vive.Core.Reference.Library.WordSet.Algebra.Cursor
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]
def again (x : Cursor K) := if x.live then !(x.accepts x.item) else x.mode.both
def move (x : Cursor K) := if x.live then x.advance else x.turn
private theorem decreases {x : Cursor K} (h : x.again) : x.move.extent<x.extent := by
  unfold again at h;unfold move;split
  · rename_i e
    have n : 0<x.hit.1 := (SetScan.found x.rest (present e)).1
    have fit := x.inside
    simp only [extent,advance,stop] at *;omega
  · rename_i e
    rw [if_neg e] at h
    unfold extent
    rw [if_pos h]
    change x.right.top-0+0<_;omega

def run (x : Cursor K) : Cursor K × Nat :=
  if _ : x.again then
    let r := run x.move
    (r.1,x.cost+1+r.2)
  else (x,x.cost+1)
termination_by x.extent
decreasing_by apply decreases;assumption
theorem repeats {x : Cursor K} (h : x.again) :
    x.run=(x.move.run.1,x.cost+1+x.move.run.2) := by rw [run,dif_pos h]
theorem finishes {x : Cursor K} (h : ¬x.again) : x.run=(x,x.cost+1) := by rw [run,dif_neg h]

private theorem more {x : Cursor K} (h : x.again) :
    x.move.pending=x.pending ∧ x.move.inputs=x.inputs := by
  unfold again at h;unfold move;split
  · rename_i e
    simp only [if_pos e,Bool.not_eq_true'] at h
    rw [leaves e,h]
    exact ⟨rfl,rfl⟩
  · rename_i e
    rw [if_neg e] at h
    have n : x.mode≠.right := by intro eq;rw [eq] at h;contradiction
    rw [boundary e,if_pos h,inputs,inputs,if_neg n]
    exact ⟨rfl,rfl⟩

theorem selected (x : Cursor K) :
    let y := x.run.1
    y.inputs=x.inputs ∧ y.mem=x.mem ∧ y.policy=x.policy ∧
      x.pending=if y.live then y.item::y.advance.pending else [] := by
  induction x using run.induct with
  | case1 x h ih =>
    simp only [repeats h]
    obtain ⟨keys,sets⟩ := more h
    have m : x.move.mem=x.mem ∧ x.move.policy=x.policy := by unfold move;split <;> exact ⟨rfl,rfl⟩
    exact ⟨ih.1.trans sets,ih.2.1.trans m.1,ih.2.2.1.trans m.2,keys.symm.trans ih.2.2.2⟩
  | case2 x h =>
    simp only [finishes h,true_and]
    split
    · rename_i e
      simp [again,e] at h;rw [leaves e,if_pos h]
    · rename_i e
      simp only [again,if_neg e] at h;rw [boundary e,if_neg h]

def visit (x : Cursor K) : Adapter.Visit :=
  let (y,n) := x.run
  ⟨x.token,y.live,y.output,x.mem,x.policy,n⟩
end Vive.Core.Reference.Library.WordSet.Algebra.Cursor
