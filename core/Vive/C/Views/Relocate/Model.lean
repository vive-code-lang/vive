-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Memory
import Vive.C.Copying.Ordered.Model

/-! An in-place byte traversal takes each sample before its store.
    Descending cursors start just beyond their first element. -/
namespace Vive.C.Views.Relocate

structure Job where
  view : Descriptor
  src : UInt64
  dst : UInt64
  laps : UInt64
  down : Bool
  deriving Repr

def Job.pos (j : Job) (start : UInt64) (i : Nat) := if j.down then start-i.toUInt64 else start+i.toUInt64

def Job.address (j : Job) (start : UInt64) (i : Nat) := j.pos start (if j.down then i+1 else i)

def Job.low (j : Job) (start : UInt64) (k : Nat) := if j.down then start.toNat-k else start.toNat

def Job.region (j : Job) (base count : Nat) : Copying.Ordered.Region :=
  ⟨count,base+j.low j.src count,base+j.low j.dst count,j.down⟩

structure Sample where
  heap : Heap
  last : Option UInt8

def Job.history (j : Job) (heap : Heap) : Nat → Option Sample
  | 0 => some ⟨heap,none⟩
  | k+1 => do
    let prior ← j.history heap k
    let x ← j.view.load? prior.heap (j.address j.src k)
    let out ← j.view.store? prior.heap (j.address j.dst k) x
    return ⟨out,some x⟩

def Job.fits (j : Job) (start : UInt64) := if j.down then
  j.laps.toNat ≤ start.toNat ∧ start.toNat ≤ j.view.len.toNat
else start.toNat + j.laps.toNat ≤ j.view.len.toNat

structure Room (j : Job) : Prop where
  src : j.fits j.src
  dst : j.fits j.dst

end Vive.C.Views.Relocate
