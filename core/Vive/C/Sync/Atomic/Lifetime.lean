-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Execute

/-! Validity and lifetime of a supplied native handle. A creation may fail or return a fresh, non-null allocation. A caller acts through a currently live handle, and the reference count must fit size_t when cloning. The resulting table is live, with no decrement underflow or possible resurrection by a stale handle. -/
namespace Vive.C.Sync.Atomic

structure Live (h : Heap) : Prop where
  nil : h 0 = none
  positive : ∀ k c, h k = some c → c.refs ≠ 0

def Live.empty : Live (fun _ => none) := ⟨rfl,fun _ _ e => by cases e⟩

inductive Ready (h : Heap) : Request → Prop where
  | declined : Ready h (.create initial none)
  | create (free : h k = none) (pos : k ≠ 0) : Ready h (.create initial (some k))
  | clone (got : h k = some c) (room : c.refs.toNat+1 < 2^64) : Ready h (.clone k)
  | release (got : h k = some c) : Ready h (.release k)
  | load (got : h k = some c) : Ready h (.load k)
  | store (got : h k = some c) : Ready h (.store k x)
  | modify (got : h k = some c) : Ready h (.modify k f x)
  | compare (got : h k = some c) : Ready h (.compare k e y)

theorem Live.nonzero (live : Live h) (got : h k = some c) : k ≠ 0 := by
  rintro rfl; rw [live.nil] at got; cases got

theorem Live.insert {c : Cell} (live : Live h) (ne : k ≠ 0) (count : c.refs ≠ 0) : Live (put h k (some c)) := by
  constructor
  · simp [put,Ne.symm ne,live.nil]
  · intro i x e
    unfold put at e
    split at e
    · cases e; exact count
    · exact live.positive _ _ e

theorem Live.erase (live : Live h) (k : Key) : Live (put h k none) := by
  constructor
  · simp [put,live.nil]
  · intro i x e
    unfold put at e
    split at e
    · cases e
    · exact live.positive _ _ e

theorem Live.post (live : Live h) (stored : h k = some c) : Live (post h k c order act out).heap := by
  simp only [Atomic.post]
  split
  · exact live.insert (live.nonzero stored) (live.positive k c stored)
  · exact live

theorem inc {n : UInt64} (room : n.toNat+1 < 2^64) : (n+1 : UInt64).toNat = n.toNat+1 := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt room

theorem dec (live : (n : UInt64) ≠ 0) : (n-1).toNat = n.toNat-1 := by
  have pos : n.toNat ≠ 0 := fun e => live (UInt64.toNat_inj.mp e)
  exact UInt64.toNat_sub_of_le n 1 (UInt64.le_iff_toNat_le.mpr (by change 1 ≤ n.toNat; omega))

variable {h : Heap}

theorem Checked.total (s : Checked text) (ok : Ready h q) : ∃ out, Atomic.run text h q = some out := by
  cases ok <;> simp [s.run,Code.eval,Request.op,Op.expected, *]

theorem Checked.live (s : Checked text) (live : Live h) (ok : Ready h q)
    (ran : Atomic.run text h q = some out) : Live out.heap := by
  rw [s.run] at ran
  cases ok with
  | declined => cases ran; exact live
  | create free pos => cases ran; exact live.insert pos (show (1:UInt64) ≠ 0 by decide)
  | @clone k c got room =>
    simp only [Request.op,Op.expected,Code.eval,got,Option.map_some] at ran
    cases ran
    apply live.insert (live.nonzero got)
    intro z
    have hp := inc room
    change c.refs + 1 = 0 at z
    rw [z,UInt64.toNat_zero] at hp
    omega
  | @release k c got =>
    simp only [Request.op,Op.expected,Code.eval,got,Option.map_some] at ran
    cases ran
    by_cases last : c.refs = 1
    · simp [decreased,last,live.erase]
    have valid : c.refs - 1 ≠ 0 := by
      intro z
      apply last
      have eq := congrArg (· + 1) z
      simpa using eq
    simp only [decreased,beq_eq_false_iff_ne.mpr last,Bool.false_eq_true,↓reduceIte]
    exact live.insert (live.nonzero got) valid
  | load got | store got | modify got =>
    simp only [Request.op,Op.expected,Code.eval,got,Option.map_some] at ran
    cases ran
    exact live.post got
  | compare got =>
    simp only [Request.op,Op.expected,Code.eval,got,Option.map_some] at ran
    cases ran
    simp only [Atomic.compare]
    split <;> exact live.post got

end Vive.C.Sync.Atomic
