-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered.Offsets

/-! Extract the helper calls in execution order. Incrementing a
    size_t uses unsigned 64-bit arithmetic. The step budget counts
    loop iterations and a completed schedule consumes no more fuel. -/
namespace Vive.C.Copying.Ordered

inductive Routine where
  | disjoint
  | move
  | temporary
  | fill (first : Nat)
  deriving Repr, DecidableEq

structure Call extends Transfer where
  routine : Routine
  deriving Repr, DecidableEq

def Call.snapshot (c : Call) (heap : Bytes α) : Bytes α :=
  match c.routine with
  | .fill first =>
    let byte := heap (c.src+first)
    fun i => if c.dst ≤ i ∧ i < c.dst+c.n then byte else heap i
  | _ => c.toTransfer.snapshot heap

def Call.apply (lib : Library) (heap : Bytes α) (c : Call) : Bytes α :=
  match c.routine with
  | .disjoint => lib.bytes (2^64-1) c.n c.src c.dst heap
  | .move | .fill _ => c.snapshot heap
  | .temporary =>
    let buffer := fun i => heap (c.src+i)
    fun i => if c.dst ≤ i ∧ i < c.dst+c.n then buffer (i-c.dst) else heap i

def execute (lib : Library) (calls : List Call) (heap : Bytes α) := calls.foldl (Call.apply lib) heap

def context (r : Region) (w d i : Nat) : Context := ⟨r.n,r.reverse,d,w,i,0⟩

def grow (e : Offsets) (r : Region) (w d : Nat) : Nat → Nat → Option (List Call)
  | 0,done => if done ≥ r.n then some [] else none
  | k+1,done => if done ≥ r.n then some [] else do
    let c := context r w d done
    let count ← c.get e.size
    let c := {c with count}
    let to_ ← c.get e.target
    let from_ ← c.get e.source
    let tail ← grow e r w d k ((done+count) % (2^64))
    return ⟨⟨count,r.dst+from_,r.dst+to_⟩,.disjoint⟩ :: tail

def small (e : Offsets) (r : Region) (w d : Nat) : Nat → Nat → Option (List Call)
  | 0,i => if i ≥ r.n then some [] else none
  | k+1,i => if i ≥ r.n then some [] else do
    let at_ ← (context r w d i).get e.current
    let cell ← if d = w then do
      let first ← (context r w d 0).get e.first
      pure (Call.mk ⟨w,r.src+first,r.dst+at_⟩ .disjoint)
    else pure (Call.mk ⟨w,r.src+at_,r.dst+at_⟩ .temporary)
    let tail ← small e r w d k ((i+w) % (2^64))
    return cell :: tail

def displacement (r : Region) :=
  if r.reverse then (r.src.toUInt64-r.dst.toUInt64).toNat else (r.dst.toUInt64-r.src.toUInt64).toNat

-- The checked disjoint library fixes VV_SMALL_COPY_BYTES at 64.
abbrev doubles (r : Region) (w d : Nat) := d ≥ w ∧ ¬(d = w ∧ r.n ≤ 64 ∧ r.n ≤ (16*w) % (2^64))

def dependent (e : Offsets) (r : Region) (w d : Nat) : Option (List Call) := do
  if doubles r w d then
    let first ← (context r w d 0).get e.first
    let more ← grow e r w d r.n d
    return ⟨⟨d,r.src+first,r.dst+first⟩,.disjoint⟩ :: more
  small e r w d r.n 0

def schedule (e : Offsets) (r : Region) (w : Nat) (overlaps : Option Bool) : Option (List Call) := do
  if r.dst == r.src || r.n == 0 then return []
  if !(← overlaps) then return [⟨r.whole,.disjoint⟩]
  if r.reverse == decide (r.dst > r.src) then return [⟨r.whole,.move⟩]
  let d := displacement r
  if d = 1 ∧ w = 1 then
    let first ← (context r w d 0).get e.first
    return [⟨r.whole,.fill first⟩]
  dependent e r w d

end Vive.C.Copying.Ordered
