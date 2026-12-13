-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Edit.Model

namespace Vive.Core.Reference.Library.Collection.Dense.Edit
open Machine
def refusal (ordered : Bool) := if ordered then 7 else 6
def size (ordered : Bool) := if ordered then 4 else 3
def code (ordered : Bool) (finish : String) : List Instr :=
  [.step (.len (size ordered) 0) 1 1,.step (.cmp .lt (.reg 1) (.reg (size ordered))) 2 (refusal ordered)] ++
  if ordered then
    [.step (.compactOpen 3 0 (.reg 1)) 3 7,.step (.compactNext 3 2) 4 6,
     .step (.call finish [] [3,0] []) 5 5,.ret true,.step (.compactClose 0 3) 7 6,.ret false]
  else
    [.step (.bin .sub 4 (.reg 3) (.lit 1)) 3 3,.step (.swap 0 (.reg 1) (.reg 4)) 4 6,
     .step (.take 0 2) 5 6,.ret true,.ret false]

abbrev Selected (q : CheckedProc) (ordered : Bool) (finish := "") := Body q (code ordered finish) 2

def Request.work (r : Request) (ordered : Bool) :=
  (r.args r.items none ++ #[none,none]).set! (size ordered) (word r.n.toUInt64)

theorem Selected.preflight (c : Selected q ordered finish) (r : Request)
    (inside : ∀ _ : r.i < r.n, Returns p r.policy (fuel+1) ⟨q,2,r.work ordered⟩ r.mem
      (r.remove ordered).ok (r.remove ordered).out (r.remove ordered).final) :
    (r.remove ordered).runs p q (fuel+3) := by
  let f := r.args r.items none ++ #[none,none]
  let s := r.work ordered
  have len : runOp r.policy f r.mem (.len (size ordered) 0) = .ok ⟨true,s,r.mem⟩ := rfl
  have cmp : runOp r.policy s r.mem (.cmp .lt (.reg 1) (.reg (size ordered))) =
      .ok ⟨decide (r.i < r.n),s,r.mem⟩ := by rw [←r.test]; cases ordered <;> rfl
  unfold Adapter.Call.runs Machine.frame
  rw [entry_vacant_locals c.vacant]
  have end_ : q.code[refusal ordered]? = some (.ret false) := by cases ordered <;> exact c.site _
  by_cases ok : r.i < r.n
  · rw [decide_eq_true ok] at cmp
    exact ((inside ok).before (step (c.site 1) cmp)).before (step (c.site 0) len)
  · rw [decide_eq_false ok] at cmp
    simp only [Request.remove,dif_neg ok,decide_eq_false ok]
    refine ⟨s,(step (c.site 0) len).trans ((step (c.site 1) cmp).trans (ret end_)),?_⟩
    cases ordered <;> rfl

theorem swapRemove (c : Selected q false) (r : Request) : (r.remove false).runs p q 6 := by
  apply c.preflight (fuel:=3)
  intro inside
  let moved := r.moved inside
  let s := r.work false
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
  let body ← body? q (code false "") 2
  return ⟨⟨6,0⟩,fun r => (swapRemove body.down r).extend (by simp [Adapter.Cost.bound])⟩
end Vive.Core.Reference.Library.Collection.Dense.Edit
