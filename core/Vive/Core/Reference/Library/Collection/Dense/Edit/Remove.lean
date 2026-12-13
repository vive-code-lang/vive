-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Compaction.Finish
import Vive.Core.Reference.Library.Collection.Dense.Edit.Preflight

namespace Vive.Core.Reference.Library.Collection.Dense.Edit
open Machine
open Library.Compaction

structure Removes (p : Checked) (q : CheckedProc) where
  finish : Worker p (fun q => PLift (Library.Compaction.Finish.Certificate q))
  body : Selected q true finish.name

private theorem closed (h : Removes p q) (r : Request) :
    let c : Core.Compaction Value := ⟨r.front.toArray,1,r.tail⟩
    Returns p r.policy (2*r.tail.length+4) (Machine.frame h.finish.proc (Finish.args r.cap c)) r.mem
      true #[none,r.owner (r.front ++ r.tail).toArray] r.mem := by
  let c : Core.Compaction Value := ⟨r.front.toArray,1,r.tail⟩
  have extent : c.pending.size = r.tail.length := by simp [c]
  have result : c.finish = (r.front ++ r.tail).toArray := by simp [Core.Compaction.finish,Core.Compaction.contents,c]
  have fits : Core.Compaction.Finish.cost c ≤ 2*r.tail.length+4 := by
    unfold Core.Compaction.Finish.cost; rw [extent]; split <;> omega
  have run := h.finish.cert.down.exact (p:=p) (policy:=r.policy) (cap:=r.cap) (m:=r.mem) c (2*r.tail.length+4)
  rw [if_pos fits,result] at run
  exact ⟨_,run,rfl⟩

theorem Removes.executes (h : Removes p q) (r : Request) :
    (r.remove true).runs p q (10+2*(r.remove true).units) := by
  have n : 10+2*(r.remove true).units = (2*r.tail.length+7)+3 := by simp only [Request.remove,↓reduceIte]; omega
  rw [n]
  apply h.body.preflight
  intro inside
  let s := r.work true
  let state := fun (cursor : Core.Compaction Value) out =>
    #[none,word r.first,out,some (.compact r.cap cursor),word r.n.toUInt64]
  let at_ := Core.Compaction.startAt r.items r.i
  let cursor : Core.Compaction Value := ⟨r.front.toArray,1,r.tail⟩
  let opened := state at_ none
  let taken := state cursor (some r.items[r.i])
  let out := r.args (r.front ++ r.tail).toArray (some r.items[r.i])
  let done := out ++ #[none,word r.n.toUInt64]
  have root : readBuffer s 0 = .ok (r.cap,r.items) := rfl
  have index : readArg s (.reg 1) = .ok r.first := rfl
  have open_ : runOp r.policy s r.mem (.compactOpen 3 0 (.reg 1)) = .ok ⟨true,opened,r.mem⟩ := by
    have safe : ¬r.first.toNat > r.items.size := Nat.not_lt_of_ge (Nat.le_of_lt inside)
    simp only [runOp,root,index,safe,bind,Except.bind,↓reduceIte]; rfl
  have start : at_.next = some (r.items[r.i],cursor) := by
    have offset : r.front.length = r.i := by simp [Request.front,Nat.min_eq_left (Nat.le_of_lt inside)]
    simpa only [offset] using Core.Compaction.startAt_next_split r.items r.front r.tail r.items[r.i] (r.split inside)
  have view : readCompact opened 3 = .ok (r.cap,at_) := rfl
  have pick : runOp r.policy opened r.mem (.compactNext 3 2) = .ok ⟨true,taken,r.mem⟩ := by
    simp only [runOp,view,bind,Except.bind,start]; rfl
  have site : q.code[4]? = some (.step (.call h.finish.name [] [3,0] []) 5 5) := h.body.site 4
  have pass : ([3,0].map fun i => taken[i]!).toArray = Finish.args r.cap cursor := rfl
  have rest : Returns p r.policy 1 ⟨q,5,done⟩ r.mem true out r.mem := ⟨_,ret (h.body.site 5),rfl⟩
  have work := h.finish.call site pass (closed h r) (Nat.le_refl 2) rfl rest
  simp only [Request.remove,dif_pos inside,decide_eq_true inside,↓reduceIte]
  exact (work.before (step (h.body.site 3) pick)).before (step (h.body.site 2) open_)

def remove? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (fun r : Request => r.remove true) p q) := do
  let worker ← Worker.find? p q 4 Finish.certify?
  let body ← body? q (code true worker.name) 2
  let h : Removes p q := ⟨worker,body.down⟩
  return ⟨⟨10,2⟩,h.executes⟩
end Vive.Core.Reference.Library.Collection.Dense.Edit
