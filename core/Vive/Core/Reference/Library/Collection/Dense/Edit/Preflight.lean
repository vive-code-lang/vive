-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Edit.Model

namespace Vive.Core.Reference.Library.Collection.Dense.Edit
open Machine
private def code : List Instr :=
  [.step (.len 3 0) 1 1,.step (.cmp .lt (.reg 1) (.reg 3)) 2 6,
   .step (.bin .sub 4 (.reg 3) (.lit 1)) 3 3,.step (.swap 0 (.reg 1) (.reg 4)) 4 6,
   .step (.take 0 2) 5 6,.ret true,.ret false]

private abbrev Selected (q : CheckedProc) := Body q code 2

private def Request.work (r : Request) :=
  (r.args r.items none ++ #[none,none]).set! 3 (word r.n.toUInt64)

private theorem preflight (c : Selected q) (r : Request)
    (inside : ∀ _ : r.i < r.n, Returns p r.policy (fuel+1) ⟨q,2,r.work⟩ r.mem
      (r.remove false).ok (r.remove false).out (r.remove false).final) :
    (r.remove false).runs p q (fuel+3) := by
  let f := r.args r.items none ++ #[none,none]
  let s := r.work
  have len : runOp r.policy f r.mem (.len 3 0) = .ok ⟨true,s,r.mem⟩ := rfl
  have cmp : runOp r.policy s r.mem (.cmp .lt (.reg 1) (.reg 3)) =
      .ok ⟨decide (r.i < r.n),s,r.mem⟩ := by rw [←r.test]; rfl
  unfold Adapter.Call.runs Machine.frame
  rw [entry_vacant_locals c.vacant]
  have end_ : q.code[6]? = some (.ret false) := c.site 6
  by_cases ok : r.i < r.n
  · rw [decide_eq_true ok] at cmp
    exact ((inside ok).before (step (c.site 1) cmp)).before (step (c.site 0) len)
  · rw [decide_eq_false ok] at cmp
    simp only [Request.remove,dif_neg ok,decide_eq_false ok]
    refine ⟨s,(step (c.site 0) len).trans ((step (c.site 1) cmp).trans (ret end_)),?_⟩
    rfl

private theorem swapRemove (c : Selected q) (r : Request) : (r.remove false).runs p q 6 := by
  apply preflight c (fuel:=3)
  intro inside
  let moved := r.moved inside
  let s := r.work
  let t := s.set! 4 (word r.last.toUInt64)
  let u := t.set! 0 (r.owner moved)
  let out := (u.set! 0 (r.owner moved.pop)).set! 2 (some r.items[r.i])
  have sub : runOp r.policy s r.mem (.bin .sub 4 (.reg 3) (.lit 1)) = .ok ⟨true,t,r.mem⟩ := by
    unfold t Request.last
    rw [←word_sub (show 1 ≤ r.n by omega)]
    rfl
  have root : readBuffer t 0 = .ok (r.cap,r.items) := rfl
  have a : readArg t (.reg 1) = .ok r.first := rfl
  have b : readArg t (.reg 4) = .ok r.last.toUInt64 := rfl
  have lt := r.lastInside inside
  have pos : r.last.toUInt64.toNat = r.last := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans lt r.fits)
  have swap : runOp r.policy t r.mem (.swap 0 (.reg 1) (.reg 4)) = .ok ⟨true,u,r.mem⟩ := by
    simp only [runOp,root,a,b,bind,Except.bind,pos,IndexedBuffer.swap]
    rw [dif_pos inside,dif_pos lt]; rfl
  have held : readBuffer u 0 = .ok (r.cap,moved) := rfl
  have take : runOp r.policy u r.mem (.take 0 2) = .ok ⟨true,out,r.mem⟩ := by
    simp only [runOp,held,bind,Except.bind,show moved.back? = some r.items[r.i] from r.back inside]
    rfl
  simp only [Request.remove,dif_pos inside,decide_eq_true inside,Bool.false_eq_true,↓reduceIte]
  exact ⟨out,(step (c.site 2) sub).trans ((step (c.site 3) swap).trans
    ((step (c.site 4) take).trans (ret (c.site 5)))),rfl⟩

def swapRemove? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (fun r : Request => r.remove false) p q) := do
  let body ← body? q code 2
  return ⟨⟨6,0⟩,fun r => (swapRemove body.down r).extend (by simp [Adapter.Cost.bound])⟩
end Vive.Core.Reference.Library.Collection.Dense.Edit
