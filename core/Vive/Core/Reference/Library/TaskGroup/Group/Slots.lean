-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Create
import Vive.Core.Reference.Library.TaskGroup.Group.Storage

/-! Capture the identity and role of each operand across the
    query, creation, dispatch, arena finish and recovery calls. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Dialogue (Env itemAt wordAt)
open SharedCell (handle)
open Lane (arg scalar)
variable {x : Input} {e : Env} {id_ : UInt64}

def First (x : Input) (i : Nat) (e : Env) := e.values i = x.args

theorem First.bind (h : First x i e) : First x (i+1) (e.bind slots m) := h

def Counted (x : Input) (i : Nat) (e : Env) := e.values i = measured x

theorem Counted.bind (h : Counted x i e) : Counted x (i+1) (e.bind slots m) := h

def Opened (id_ : UInt64) (i : Nat) (e : Env) := Prefix (SharedCell.Creation.handles id_) (e.values i)

theorem Opened.bind (h : Opened id_ i e) : Opened id_ (i+1) (e.bind slots m) := h

def Prepared (x : Input) (i : Nat) (e : Env) := e.values i = held x

theorem Prepared.bind (h : Prepared x i e) : Prepared x (i+1) (e.bind slots m) := h

private theorem scalar_eq (h : some (arg e i j) = word n) : Lane.scalar e i j = n := by
  change (match arg e i j with | .word a => a | _ => 0) = _
  rw [Option.some.inj h]

theorem First.token (h : First x i e) : some (arg e i 0) = Cancellation.packed x.token := by
  unfold arg; rw [h]; rfl

theorem First.jobs (h : First x i e) : arg e i 1 = x.buffer := by unfold arg; rw [h]; rfl

theorem First.workers (h : First x i e) : Lane.scalar e i 2 = x.workers := by
  apply scalar_eq; unfold arg; rw [h]; rfl

theorem First.args (h : First x i e) : e.slots (inputs i) = x.args := by
  change #[some (arg e i 0),some (arg e i 1),word (Lane.scalar e i 2),none] = _
  rw [h.token,h.jobs,h.workers]; rfl

theorem First.query (h : First x 1 e) : e.slots queryArgs = raw (Cancellation.packed x.token) := by
  change #[some (arg e 1 0),none] = _
  rw [h.token]; rfl

theorem First.request (h : First x 2 e) : e.slots createArgs = SharedCell.Creation.args x.buffer := by
  change #[some (arg e 2 1),none,none] = _
  rw [h.jobs]; rfl

theorem Counted.quantity (h : Counted x i e) : Lane.scalar e i 0 = x.count := by
  apply scalar_eq; unfold arg; rw [h]; rfl

theorem Counted.size (h : Counted x i e) : e.slots #[wordAt i 0] = measured x := by
  change #[word (Lane.scalar e i 0)] = _
  rw [h.quantity]; rfl

theorem Opened.root (h : Opened id_ i e) : arg e i 1 = handle id_ := by
  unfold arg; rw [Prefix.read h 1 (by change 1 < 3; decide)]; rfl

theorem Opened.share (h : Opened id_ i e) : arg e i 2 = handle id_ := by
  unfold arg; rw [Prefix.read h 2 (by change 2 < 3; decide)]; rfl

theorem Opened.returning (h : Opened id_ i e) : e.slots #[itemAt i 1,itemAt i 2,.vacant] =
    Recovery.args (x.scope base clones ty id_) := by
  change #[some (arg e i 1),some (arg e i 2),none] = _
  rw [h.root,h.share]; rfl

theorem Prepared.pool (h : Prepared x i e) : arg e i 0 = descriptor x.pool := by unfold arg; rw [h]; rfl

theorem Prepared.take (h : Prepared x i e) : e.slots #[itemAt i 0] = held x := by
  change #[some (arg e i 0)] = _
  rw [h.pool]; rfl

theorem First.dispatch (first : First x 4 e) (size : Counted x 3 e) (got : Opened id_ 1 e) (pool : Prepared x 0 e) :
    e.slots workerArgs = Workers.actual (x.scope base clones ty id_).lent x.pool x.lanes := by
  change #[some (arg e 1 2),some (.reference (arg e 0 0)),some (arg e 4 0),
    word (if (decide (Lane.scalar e 3 0 < Lane.scalar e 4 2)) then Lane.scalar e 3 0 else Lane.scalar e 4 2)] = _
  rw [got.share,pool.pool,first.token,first.workers,size.quantity]
  simp only [decide_eq_true_eq]; rfl

theorem First.empty (h : First x i e) (got : e.values 0 = box x.bare) :
    e.slots (output i (itemAt i 1) (itemAt 0 0)) = x.finish x.buffer (some x.bare) := by
  change #[some (arg e i 0),some (arg e i 1),word (Lane.scalar e i 2),some (arg e 0 0)] = _
  rw [h.token,h.jobs,h.workers]; unfold arg; rw [got]; rfl

theorem First.complete (h : First x i e) (jobs : e.values 0 = Recovery.result buffer) (slots : e.values 1 = box v) :
    e.slots (output i (itemAt 0 2) (itemAt 1 0)) = x.finish buffer (some v) := by
  change #[some (arg e i 0),some (arg e 0 2),word (Lane.scalar e i 2),some (arg e 1 0)] = _
  rw [h.token,h.workers]; unfold arg; rw [jobs,slots]; rfl

theorem First.failed (h : First x i e) (jobs : e.values 0 = Recovery.result x.buffer) :
    e.slots (output i (itemAt 0 2) .vacant) = x.args := by
  change #[some (arg e i 0),some (arg e 0 2),word (Lane.scalar e i 2),none] = _
  rw [h.token,h.workers]; unfold arg; rw [jobs]; rfl

theorem status (h : Prefix (checkedArgs x flag) (e.values 0)) : clear.holds e = !flag := by
  have bit : Lane.scalar e 0 1 = bits flag := by
    apply scalar_eq; unfold arg; rw [h.read 1 (by change 1 < 2; decide)]; rfl
  change (Lane.scalar e 0 1 == 0) = _
  rw [bit]
  cases flag <;> rfl

theorem Counted.zero (h : Counted x 1 e) : Group.zero.holds e ↔ x.jobs.size = 0 := by
  change (Lane.scalar e 1 0 == 0) = true ↔ _
  rw [h.quantity,beq_iff_eq,←UInt64.toNat_inj]
  simp

end Vive.Core.Reference.Library.TaskGroup.Group
