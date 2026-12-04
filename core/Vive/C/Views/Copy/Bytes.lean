-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Memory

/-! Read and write one octet at each offset in increasing order.
    A completed payload also remembers the final octet for the
    residual execution. -/
namespace Vive.C.Views.Copy

structure Job where
  input : Descriptor
  output : Descriptor
  count : UInt64

/-- The memcpy contract is defined only on separate byte ranges. -/
def Job.disjoint (j : Job) :=
  match j.input.data,j.output.data with
  | some a,some b => a.region ≠ b.region ∨ a.offset+j.count.toNat ≤ b.offset ∨ b.offset+j.count.toNat ≤ a.offset
  | _,_ => True
instance : Decidable (Job.disjoint j) := by unfold Job.disjoint; split <;> infer_instance

structure Payload where
  heap : Heap
  last : Option UInt8

def Job.bytes (j : Job) (pos : UInt64) (pending : Nat) (state : Payload) : Option Payload := do
  match pending with
  | 0 => return state
  | n+1 =>
    let b ← j.input.load? state.heap pos
    let m ← j.output.store? state.heap pos b
    j.bytes (pos+1) n ⟨m,some b⟩

def Job.copy (j : Job) (m : Heap) := j.bytes 0 j.count.toNat ⟨m,none⟩

/-- Physical bytes consumed by a contiguous transfer. -/
inductive Sequence (j : Job) : Nat → Nat → Heap → Heap → Prop where
  | done : Sequence j i 0 m m
  | next (load : j.input.load? m i.toUInt64 = some b) (store : j.output.store? m i.toUInt64 b = some h)
      (rest : Sequence j (i+1) k h out) : Sequence j i (k+1) m out

theorem sequence {j : Job} {i : Nat} (done : j.bytes i.toUInt64 k st = some out) : Sequence j i k st.heap out.heap := by
  induction k generalizing st i with
  | zero => cases done; exact .done
  | succ n ih =>
    obtain ⟨b,read,more⟩ := Option.bind_eq_some.mp done
    obtain ⟨heap,write,tail⟩ := Option.bind_eq_some.mp more
    have same : (i+1).toUInt64 = i.toUInt64+1 := by simp
    refine .next read write (ih (st:=⟨heap,some b⟩) ?_)
    rw [same]
    exact tail

theorem Job.transferred {j : Job} (result : j.copy m = some out) : Sequence j 0 j.count.toNat m out.heap :=
  sequence (i:=0) (st:=⟨m,none⟩) result

end Vive.C.Views.Copy
