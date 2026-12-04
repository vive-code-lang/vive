-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Shared.Machine
import Vive.C.Sync.Atomic.Lifetime

/-! Shares account for every borrower, including the guard while the mutex is held. Release returns an outstanding share other than the current guard. Retaining a live cell at count zero uses its root. The only handle that may close is this root. Physical correctness needs a fresh allocation and representable counts. -/
namespace Vive.C.Sync.Shared

def Cell.safe (c : Cell α) := c.count = 0 → c.owner = none

structure Live (h : Heap α) : Prop where
  nil : h 0 = none
  safe : ∀ k c, h k = some c → c.safe

inductive Ready (h : Heap α) : Request α → Prop
  | denied : Ready h (.create v none init)
  | fresh (free : h k = none) (positive : k ≠ 0) : Ready h (.create v (some k) init)
  | retain (got : h k = some c) (fits : c.count.toNat+1 < 2^64) : Ready h (.retain k)
  | release (got : h k = some c) (positive : c.count ≠ 0) (other : c.count = 1 → c.owner = none) : Ready h (.release k)
  | close {obs : Option UInt64} (got : h k = some c) (coherent : obs.getD c.count = 0 → c.count = 0) : Ready h (.close k obs)
  | lock (got : h k = some c) (positive : c.count ≠ 0) : Ready h (.lock k actor wait err)
  | unlock (got : h k = some c) (owns : c.owner = some actor) : Ready h (.unlock k actor v)

def Live.empty : Live (fun _ => (none : Option (Cell α))) := ⟨rfl,fun _ _ h => by cases h⟩

theorem Live.positive (l : Live h) (hit : h k = some c) : k ≠ 0 := by rintro rfl; rw [l.nil] at hit; cases hit

theorem Live.insert (l : Live h) (k : Key) (nonzero : k ≠ 0) (ok : c.safe) : Live (put h k (some c)) := by
  constructor
  · simp [put,Ne.symm nonzero,l.nil]
  · intro i cell found
    unfold put at found
    split at found
    · cases found; exact ok
    · exact l.safe _ _ found

theorem Live.erase (l : Live h) (k : Key) : Live (put h k none) := by
  constructor
  · simp [put,l.nil]
  · intro i cell found
    unfold put at found
    split at found
    · cases found
    · exact l.safe _ _ found

variable {h : Heap α} {q : Request α} {out : Outcome α}
variable (lib : Checked text) (ready : Ready h q)
include lib ready

theorem Checked.total : ∃ out, Shared.run text h q = some out := by
  cases ready <;> simp [lib.run,Code.eval,Request.op,Op.expected, *]

end Vive.C.Sync.Shared
