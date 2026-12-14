-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.VectorDedup.Model
import Vive.Core.Reference.Library.Call

/-! Recover the allocation of an empty input, or commit the last
    pending survivor before closing through the supplied finish worker. -/
namespace Vive.Core.Reference.Library.VectorDedup
open Machine

abbrev FinishWorker (p : Checked) := Worker p (fun q => PLift (Compaction.Finish.Certificate q))

theorem FinishWorker.recovers (w : FinishWorker p) (cap : Nat) (c : VectorInto.Cursor) :
    Returns p policy (Core.Compaction.Finish.cost c) (frame w.proc (Compaction.Finish.args cap c))
      m true (Compaction.Finish.output cap c.finish) m := by
  have done_ := w.cert.down.exact (cap := cap) (m := m) (p := p) (policy := policy) c (Core.Compaction.Finish.cost c)
  rw [if_pos (Nat.le_refl _)] at done_
  exact ⟨_,done_,rfl⟩

def startCode (name : String) : List Instr :=
  [.step (.compactOpen 2 0 (.lit 0)) 1 1, .step (.compactNext 2 3) 2 4,
   .step (.pack 1 [2,3]) 3 3, .ret true, .step (.call name [] [2,0] []) 5 5, .ret false]

structure Begins (p : Checked) (q : CheckedProc) where
  child : FinishWorker p
  body : Body q (startCode child.name) 2

theorem Begins.executes (h : Begins p q) (r : VectorInto.Start) : (begin_ r).runs p q 6 := by
  obtain ⟨cap,⟨xs⟩,m,policy⟩ := r
  let a := #[some (Value.buffer cap xs.toArray),none,none,none]
  let c := Core.Compaction.start xs.toArray
  let b := #[none,none,some (Value.compact cap c),none]
  have open_ := compactOpen_at policy a m 0 2 cap xs.toArray (.lit 0) 0 rfl rfl
  simp only [UInt64.reduceToNat,Nat.zero_le,↓reduceIte,Core.Compaction.startAt_zero] at open_
  cases xs with
  | nil =>
    have read : runOp policy b m (.compactNext 2 3) = .ok ⟨false,b,m⟩ := rfl
    let output := #[some (Value.buffer cap #[]),none]
    have rest : Returns p policy 1 ⟨q,5,a⟩ m false output m := ⟨a,ret (h.body.site 5),rfl⟩
    have called := FinishWorker.recovers (policy := policy) (m := m) h.child cap c
    rw [show Core.Compaction.Finish.cost c = 2 from if_pos (Or.inl rfl),
        show c.finish = #[] from Core.Compaction.finish_start _] at called
    have restore : Returns p policy 4 ⟨q,4,b⟩ m false output m :=
      h.child.call (n := 2) (fuel := 1) (h.body.site 4) rfl called (by change 2 ≤ 3; decide) rfl rest
    dsimp only [Adapter.Call.runs,begin_]
    rw [frame,entry_vacant_locals h.body.vacant]
    exact (restore.before (step (h.body.site 1) read)).before (step (h.body.site 0) open_)
  | cons x xs =>
    let w := Window.mk #[] 0 x xs
    let t := #[none,none,some (Value.compact cap (w.cursor 1)),some x]
    let out := #[none,some (w.scan cap),none,none]
    have read : runOp policy b m (.compactNext 2 3) = .ok ⟨true,t,m⟩ := rfl
    have save : runOp policy t m (.pack 1 [2,3]) = .ok ⟨true,out,m⟩ := rfl
    dsimp only [Adapter.Call.runs,begin_]
    rw [frame,entry_vacant_locals h.body.vacant]
    apply Returns.extend (n := 4) _ (by decide)
    exact ⟨out,(step (h.body.site 0) open_).trans
      ((step (h.body.site 1) read).trans ((step (h.body.site 2) save).trans (ret (h.body.site 3)))),rfl⟩

def finishCode (name : String) : List Instr :=
  [.step (.unpack 0 [2,3]) 1 1, .step (.compactKeep 2 3) 2 1,
   .step (.call name [] [2,1] []) 3 3, .ret true]

structure Finishes (p : Checked) (q : CheckedProc) where
  child : FinishWorker p
  body : Body q (finishCode child.name) 2

theorem Finishes.counted (h : Finishes p q) (r : Request) :
    (finish r).runs p q (Core.Compaction.Finish.cost r.value.restored + 4) := by
  let w := r.value
  let c := w.restored
  let a := #[some (w.scan r.cap),none,none,none]
  let b := #[none,none,some (Value.compact r.cap (w.cursor 1)),some w.earlier]
  let t := #[none,none,some (Value.compact r.cap c),none]
  let out := #[none,some (Value.buffer r.cap c.finish),none,none]
  let result := #[none,some (Value.buffer r.cap c.finish)]
  have split_ : runOp r.policy a r.mem (.unpack 0 [2,3]) = .ok ⟨true,b,r.mem⟩ := rfl
  have put : runOp r.policy b r.mem (.compactKeep 2 3) = .ok ⟨true,t,r.mem⟩ := rfl
  have rest : Returns p r.policy 1 ⟨q,3,out⟩ r.mem true result r.mem := ⟨out,ret (h.body.site 3),rfl⟩
  have restore : Returns p r.policy (Core.Compaction.Finish.cost c+1+1) ⟨q,2,t⟩ r.mem true result r.mem :=
    h.child.call (h.body.site 2) rfl (FinishWorker.recovers h.child r.cap c) (by change 2 ≤ 3; decide) rfl rest
  dsimp only [Adapter.Call.runs,finish]
  rw [frame,entry_vacant_locals h.body.vacant,←Window.finish]
  exact (restore.before (step (h.body.site 1) put)).before (step (h.body.site 0) split_)

theorem Finishes.executes (h : Finishes p q) (r : Request) : (finish r).runs p q (8+2*r.value.unread.length) := by
  apply Returns.extend (h.counted r)
  simp only [Core.Compaction.Finish.cost,Core.Compaction.pending_size]
  simp only [Window.restored,Core.Compaction.unread_mk]
  split <;> omega

def begin? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation begin_ p q) := do
  let child ← Worker.find? p q 4 Compaction.Finish.certify?
  let body ← body? q (startCode child.name) 2
  return ⟨⟨6,0⟩,Begins.executes ⟨child,body.down⟩⟩

def finish? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation finish p q) := do
  let child ← Worker.find? p q 2 Compaction.Finish.certify?
  let body ← body? q (finishCode child.name) 2
  return ⟨⟨8,2⟩,Finishes.executes ⟨child,body.down⟩⟩

end Vive.Core.Reference.Library.VectorDedup
