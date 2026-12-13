-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.High
import Vive.Core.Reference.Library.WordDeque.Reserve.Size

/-! Reserve returns the exact ring and allocator state. It keeps the
    original head for contiguous input or a moved low run, shifting
    the head only when moving the high run to the new end. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Reserve
open Adapter

structure Outcome (α : Type := UInt64) [Resident α] where
  ok : Bool
  deq : Ring α
  mem : Memory
def stay (r : Request α) (ok : Bool) : Outcome α := ⟨ok,r.deq,r.mem⟩

inductive Run where | linear | low | high
  deriving DecidableEq
structure Tests where
  wrap : Bool
  wide : Bool
  tie : Bool
  exact : Bool
  room : Bool
  deriving DecidableEq

def tests (r : Request α) (size : Nat) (exact : Bool) : Tests :=
  let v := r.deq
  ⟨decide v.wraps,decide (v.high ≤ v.low),decide (v.low = v.high),exact,decide (v.low ≤ v.extra size)⟩
def Tests.run (t : Tests) :=
  if !t.wrap then Run.linear else if t.room && (!t.wide || (t.tie && !t.exact)) then .low else .high

def mode (r : Request α) (size : Nat) (exact : Bool) := (tests r size exact).run
def after (r : Request α) (size : Nat) (exact : Bool) :=
  let v := r.deq
  v.relocate size (if mode r size exact = .high then v.dest size else v.head)
def issue (r : Request α) (size : Nat) := r.deq.image.allocated r.policy r.mem size
def resultAt (r : Request α) (size : Nat) (exact : Bool) : Outcome α :=
  let (ok,m) := issue r size
  ⟨ok,if ok then after r size exact else r.deq,m⟩

variable {r : Request α}

theorem low (h : mode r size exact = .low) : r.deq.low ≤ r.deq.extra size := by
  by_cases e : r.deq.low ≤ r.deq.extra size
  · exact e
  · simp [mode,Tests.run,tests,e] at h; split at h <;> contradiction
theorem high (h : mode r size exact = .high) : r.deq.wraps := by
  by_cases e : r.deq.wraps
  · exact e
  · simp [mode,Tests.run,tests,e] at h
theorem linear (h : mode r size exact = .linear) : ¬r.deq.wraps := by
  intro e
  simp [mode,Tests.run,tests,e] at h
  split at h <;> contradiction

@[simp] theorem at_ok (r : Request α) (n exact) : (resultAt r n exact).ok = (issue r n).1 := rfl
@[simp] theorem at_mem (r : Request α) (n exact) : (resultAt r n exact).mem = (issue r n).2 := rfl
theorem yes (h : (issue r n).1) : (resultAt r n e).deq = after r n e := if_pos h
theorem no (h : (issue r n).1 = false) : (resultAt r n e).deq = r.deq := if_neg (Bool.eq_false_iff.mp h)

structure Preserves (r : Request α) (o : Outcome α) : Prop where
  valid : o.deq.Valid
  items : o.deq.items = r.deq.items
  refusal : o.ok = false → o.deq = r.deq ∧ o.mem.held = r.mem.held

theorem kept (r : Request α) (ok : Bool) : Preserves r (stay r ok) := ⟨r.valid,rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem denied (e : (Reference.request p m n).1 = false) : (Reference.request p m n).2.held = m.held := by
  unfold Reference.request at *
  split
  · rfl
  · rename_i ne
    rw [if_neg ne] at e; dsimp only at e
    simp only [e,Bool.false_eq_true,↓reduceIte]

theorem preserves_at (r : Request α) (h : r.deq.Growth size) (exact : Bool) : Preserves r (resultAt r size exact) := by
  have valid : (after r size exact).Valid := by
    unfold after; dsimp only
    split
    · rename_i way; exact h.raised (high way)
    · exact h.kept
  refine ⟨?_,?_,?_⟩
  · cases ok : (issue r size).1
    · rw [no ok]; exact r.valid
    · rw [yes ok]; exact valid
  · cases ok : (issue r size).1
    · rw [no ok]
    · rw [yes ok]; rfl
  · intro refused
    exact ⟨no refused,denied refused⟩

def need (r : Request α) := r.deq.len+r.a.toNat
def width (r : Request α) (exact : Bool) := choose exact r.deq.cap (need r)
def result (r : Request α) (exact : Bool) :=
  if need r ≤ r.deq.cap then stay r true else if need r ≤ top then resultAt r (width r exact) exact else stay r false

theorem width_valid (more : r.deq.cap < need r) (ok : need r ≤ top) : r.deq.Growth (width r exact) := by
  obtain ⟨space,cap⟩ := enough exact r.valid.fits ok
  exact ⟨r.valid,Nat.lt_of_lt_of_le more space,cap⟩

theorem preserves (r : Request α) (exact : Bool) : Preserves r (result r exact) := by
  unfold result
  split
  · exact kept ..
  · rename_i more
    split
    · rename_i fit; exact preserves_at _ (width_valid (Nat.lt_of_not_ge more) fit) exact
    · exact kept ..

theorem reserved (h : (result r e).ok) : need r ≤ (result r e).deq.cap := by
  unfold result at *
  split
  · assumption
  · rename_i more
    split
    · rename_i fit
      simp only [more,fit,↓reduceIte,at_ok] at h
      rw [yes h]; exact (enough e r.valid.fits fit).1
    · rename_i too; simp [more,too,stay] at h

theorem exact_cap (h : (result r true).ok) : (result r true).deq.cap = max r.deq.cap (need r) := by
  unfold result at *
  split
  · rename_i keep; exact (Nat.max_eq_left keep).symm
  · rename_i more
    split
    · rename_i fit
      simp only [more,fit,↓reduceIte,at_ok] at h
      rw [yes h,Nat.max_eq_right (by omega)]; rfl
    · rename_i too; simp [more,too,stay] at h

theorem overflow (r : Request α) (exact : Bool) (large : top < need r) : result r exact = stay r false := by
  have fit : r.deq.cap ≤ top := r.valid.fits
  simp [result,show ¬need r ≤ r.deq.cap by omega,Nat.not_le.mpr large]

end Reserve

end Vive.Core.Reference.Library.WordDeque
