-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Producer.Opening
import Vive.Core.Reference.Library.Call

/-! The seeded protocol reuses the selected producer opening. It
    transfers the seed only once the pending owner is ready. -/
namespace Vive.Core.Reference.Library.Collection.Producer.Opening
open Machine

private def close : List Instr := [.step (.unpack 0 [1,2]) 1 1,.ret true]
private abbrev Closes (q : CheckedProc) := Body q close 1
private def returned (r : Opening) : Slots := #[none,some r.reply.owner]
private def transfer (r : Opening) : Slots :=
  #[some (role false r.reply.owner r.seed r.reply.left),none]

private theorem finish (c : Closes q) (r : Opening) :
    Returns p r.policy 2 (frame q (transfer r)) r.reply.mem true (returned r) r.reply.mem := by
  rw [frame,entry_vacant_locals c.vacant]
  let s := (transfer r).push none
  let out := (returned r).push (word r.reply.left)
  have unpack : runOp r.policy s r.reply.mem (.unpack 0 [1,2]) = .ok ⟨true,out,r.reply.mem⟩ := rfl
  exact ⟨out,(step (c.site 0) unpack).trans (ret (c.site 1)),rfl⟩

def code (prepare finish : String) : List Instr :=
  [.step (.set 7 (.reg 1)) 1 1,.step (.call prepare [] [0,7,5,6] []) 2 6,
   .step (.call finish [] [5,0] []) 3 3,.step (.set 4 (.reg 6)) 4 4,
   .step (.pack 3 [0,2,6]) 5 5,.ret true,.ret false]
structure Clones (opening : I → Opening) (p : Checked) (q : CheckedProc) where
  prepare : Library.Worker p (Adapter.Implementation (spec opening false) p)
  finish : Library.Worker p (fun x => PLift (Closes x))
  body : Body q (code prepare.name finish.name) 3

def sent (r : Opening) : Slots :=
  #[some r.owner,word r.target,some r.seed,none,none,none,none,word r.target]
def opened (r : Opening) : Slots :=
  #[none,word r.target,some r.seed,none,none,
    some (role false r.reply.owner r.seed r.reply.left),word r.reply.left,word r.target]
def ready (r : Opening) : Slots := if r.reply.ok then r.opened else r.sent
theorem resume (r : Opening) : restoreArgs r.sent [0,7,5,6] (r.after false) = r.ready := by
  unfold after ready; split <;> rfl
def settled (r : Opening) : Slots :=
  #[some r.reply.owner,word r.target,some r.seed,none,none,none,word r.reply.left,word r.target]

theorem Clones.put (h : Clones opening p q) (r : Opening) :
    Returns p r.policy 3 ⟨q,3,r.settled⟩ r.reply.mem true
      (r.pending true r.reply.owner r.reply.left) r.reply.mem := by
  let copied := r.settled.set! 4 (word r.reply.left)
  let done := r.pending true r.reply.owner r.reply.left ++ #[none,none,word r.target]
  have count : runOp r.policy r.settled r.reply.mem (.set 4 (.reg 6)) = .ok ⟨true,copied,r.reply.mem⟩ := rfl
  have pack : runOp r.policy copied r.reply.mem (.pack 3 [0,2,6]) = .ok ⟨true,done,r.reply.mem⟩ := rfl
  exact ⟨done,(step (h.body.site 3) count).trans ((step (h.body.site 4) pack).trans (ret (h.body.site 5))),rfl⟩

theorem Clones.close (h : Clones opening p q) (r : Opening) :
    Returns p r.policy 6 ⟨q,if r.reply.ok then 2 else 6,r.ready⟩ r.reply.mem r.reply.ok (r.after true) r.reply.mem := by
  by_cases ok : r.reply.ok
  · simp only [ready,after,ok,↓reduceIte]
    let staged := r.opened
    have pass : ([5,0].map fun i => staged[i]!).toArray = transfer r := rfl
    have site : q.code[2]? = some (.step (.call h.finish.name [] [5,0] []) 3 3) := h.body.site 2
    exact h.finish.call site pass (Opening.finish h.finish.cert.down r) (Nat.le_refl 2) rfl (h.put r)
  · simp only [ready,after,Bool.eq_false_iff.mpr ok,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,ret (h.body.site 6),rfl⟩

variable {I : Type} {opening : I → Opening}

def Clones.cost (h : Clones opening p q) : Adapter.Cost :=
  ⟨h.prepare.cert.cost.fixed+8,h.prepare.cert.cost.rate⟩
theorem Clones.runs (h : Clones opening p q) (x : I) :
    (spec opening true x).runs p q (h.cost.bound (opening x).units) := by
  let r := opening x
  let f := r.before true ++ #[none,none,none]
  let s := r.sent
  have copy : runOp r.policy f r.mem (.set 7 (.reg 1)) = .ok ⟨true,s,r.mem⟩ := rfl
  have site : q.code[1]? = some (.step (.call h.prepare.name [] [0,7,5,6] []) 2 6) := h.body.site 1
  have pass : ([0,7,5,6].map fun i => s[i]!).toArray = r.before false := rfl
  have ready_ : 4 ≤ (r.after false).size := by unfold after; split <;> exact Nat.le_refl 4
  have prepare := h.prepare.cert.executes x
  have continuation := h.close r
  have release := h.prepare.call site pass prepare ready_ (resume r) continuation
  have ticks : h.cost.bound r.units = h.prepare.cert.cost.bound r.units+1+6+1 := by
    simp only [cost,Adapter.Cost.bound]; omega
  unfold Adapter.Call.runs Machine.frame
  rw [entry_vacant_locals h.body.vacant,ticks]
  exact release.before (step (h.body.site 0) copy)

def seeded? [DecidableEq Instr] (opening : I → Opening)
    (read? : (p : Checked) → (q : CheckedProc) → Option (Adapter.Implementation (spec opening false) p q))
    (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (spec opening true) p q) := do
  let start ← Library.Worker.find? p q 1 (read? p)
  let end_ ← Library.Worker.find? p q 2 (fun c => body? c close 1)
  let found ← body? q (code start.name end_.name) 3
  let d : Clones opening p q := ⟨start,end_,found.down⟩
  return ⟨d.cost,d.runs⟩
end Vive.Core.Reference.Library.Collection.Producer.Opening
