-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Blocks

namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Machine
variable {p : Checked} {q : CheckedProc} {w : Bool} (h : Writes p q w) (r : Request w) (a : Plan)

def Request.current (v : Vars) (k : Nat) := {v with step := word (r.dest k)}
def Request.editing (v : Vars) (k : Nat) := r.slots a (r.current v k) a.initial (r.pattern k)
def Request.edited (v : Vars) (k : Nat) := {v with index := word (r.dest k),tmp := none}

private theorem duplicate (rd : liveAt s 3 = .ok x) (seed : Seed w x) :
    runOp pol s m (copySeed w) = .ok ⟨true,s.set! 21 (some x),m⟩ := by
  cases w
  · simp [copySeed,runOp,scalarResult,rd,bind,Except.bind,pure,Except.pure]
  · obtain ⟨n,rfl⟩ := seed rfl
    simp [copySeed,runOp,readArg,rd,bind,Except.bind,pure,Except.pure]

include h in
theorem Writes.replaceOne (v : Vars) (good : r.ok) (fixed : ¬r.trimmed) (bound : a.initial ≤ r.width)
    (left : k < a.initial) :
    run p r.policy q r.after (fuel+7) 27 (r.editing a v k) =
      run p r.policy q r.after fuel 27 (r.editing a (r.edited v k) (k+1)) := by
  have ok : k ≤ r.width := by omega
  have inside : r.start+k < (r.pattern k).size := by
    rw [r.size good ok,if_neg fixed]
    have : r.start+r.width ≤ r.live.size := Nat.le_of_not_gt fixed
    omega
  let old := (r.pattern k)[r.start+k]
  let s := r.editing a v k
  let t := r.editing a {v with index := word (r.dest k)} k
  let u := r.editing a {v with index := word (r.dest k),tmp := some r.value} k
  let f := fun x => r.slots a (r.current {r.edited v k with tmp := x} k) a.initial (r.pattern (k+1))
  let done := r.editing a (r.edited v k) (k+1)
  have test := r.test good ok bound
  rw [decide_eq_true left] at test
  have cmp : runOp r.policy s r.after (.cmp .lt (.reg 20) (.reg 12)) = .ok ⟨true,s,r.after⟩ := by
    rw [←test]; rfl
  have pos : runOp r.policy s r.after (.set 19 (.reg 20)) = .ok ⟨true,t,r.after⟩ := rfl
  have value : runOp r.policy t r.after (copySeed w) = .ok ⟨true,u,r.after⟩ := duplicate rfl r.seed
  have hold : liveAt u 0 = .ok (.buffer r.cap (r.pattern k)) := rfl
  have live : readBuffer u 0 = .ok (r.cap,r.pattern k) := rfl
  have idx : readArg u (.reg 20) = .ok (r.dest k) := rfl
  have new_ : liveAt u 21 = .ok r.value := rfl
  have swap : IndexedBuffer.exchange (r.pattern k) (r.start+k) r.value = some (r.pattern (k+1),old) := by
    simp [IndexedBuffer.exchange,inside,old,r.changeOne good inside]
  have edit : runOp r.policy u r.after (.exchange 0 (.reg 20) 21) = .ok ⟨true,f (some old),r.after⟩ := by
    simp only [runOp,hold,live,idx,new_,bind,Except.bind,r.offset good ok]
    rw [swap]; rfl
  have drop : runOp r.policy (f (some old)) r.after (.clear 21) = .ok ⟨true,f none,r.after⟩ := rfl
  have next : (f none).set! 20 (word (r.dest (k+1))) = done := rfl
  have inc : runOp r.policy (f none) r.after (.bin .add 20 (.reg 20) (.lit 1)) = .ok ⟨true,done,r.after⟩ := by
    rw [←next,←r.dest_add]; rfl
  exact (step (h.body.site 27) cmp).trans ((step (h.body.site 28) pos).trans ((step (h.body.site 29) value).trans
    ((step (h.body.site 30) edit).trans ((step (h.body.site 31) drop).trans
      ((step (h.body.site 32) inc).trans (jump (h.body.site 33)))))))

local notation "plan" => Plan.layout r h.stride
local notation "stop" => Plan.initial plan

private theorem Writes.overwrite (v : Vars) (k : Nat) (good : r.ok) (fixed : ¬r.trimmed) (inside : k ≤ stop) :
    Returns p r.policy (12*(r.width-k)+6) ⟨q,27,r.editing plan v k⟩ r.after true (r.args r.result) r.after := by
  have bound : stop ≤ r.width := (Plan.bounds r h.stride).1
  by_cases left : k < stop
  · have tail := Writes.overwrite (r.edited v k) (k+1) good fixed (by omega)
    exact (tail.before (h.replaceOne r plan v good fixed bound left)).extend (by omega)
  · have full : k = stop := by omega
    subst k
    let s := r.editing plan v stop
    have cmp : runOp r.policy s r.after (.cmp .lt (.reg 20) (.reg 12)) = .ok ⟨false,s,r.after⟩ := by
      have test := r.test good bound bound
      rw [decide_eq_false (Nat.lt_irrefl _)] at test
      rw [←test]; rfl
    exact (h.finish r (r.current v stop) good).before (step (h.body.site 27) cmp)
termination_by r.width-k
decreasing_by omega

theorem Writes.inside (v : Vars) (good : r.ok) (fixed : ¬r.trimmed) :
    Returns p r.policy (12*r.width+8) ⟨q,25,r.slots plan v stop (r.pattern 0)⟩ r.after true (r.args r.result) r.after := by
  let s := r.slots plan v stop (r.pattern 0)
  let next := {v with bound := word (r.dest stop)}
  let t := r.slots plan next stop (r.pattern 0)
  let u := r.editing plan next 0
  have bound : runOp r.policy s r.after (.set 18 (.reg 12)) = .ok ⟨true,t,r.after⟩ := rfl
  have initial : t.set! 20 (word (r.dest 0)) = u := rfl
  have start : runOp r.policy t r.after (.set 20 (.reg 1)) = .ok ⟨true,u,r.after⟩ := by
    rw [←initial,show r.dest 0 = r.first by simp [Request.dest,Request.start]]; rfl
  exact ((h.overwrite r next 0 good fixed (Nat.zero_le _)).before (step (h.body.site 26) start)).before
    (step (h.body.site 25) bound)
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
