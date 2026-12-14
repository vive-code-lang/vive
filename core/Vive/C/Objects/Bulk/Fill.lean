-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Job
import Vive.C.Objects.Bulk.Syntax

namespace Vive.C.Objects.Bulk
open Machine (Bases Vars Slots Frame)

def Gate.fillJob (g : Gate) (vars : Vars) (cells : Slots) (base : Bases) : Option Job := do
  let env := Machine.env vars cells base
  let dst ← Machine.descriptor vars cells g.dst
  return ⟨dst,dst,← env.word (.load (.outer g.index)),← env.word g.limit,g.width⟩

def Job.clipped (j : Job) :=
  {j with stop := if j.stop ≤ j.dst.length then j.stop else j.dst.length}

abbrev Job.active (j : Job) := j.first < j.stop ∧ j.first < j.dst.length

structure Job.FillFits (j : Job) (m : Memory) : Prop where
  nonempty : j.first < j.stop
  target : j.Extent m j.dst

/-- The C loop writes the same typed seed with member copies for each
    element in increasing order. Offsets are in bytes after the gate. -/
def Job.repeatedStores (j : Job) (moves : Copies) (src dst : ByteArray) : Nat → ByteArray
  | 0 => dst
  | k+1 => moves.apply src (j.repeatedStores moves src dst k) 0 (j.pos j.dst + k*j.width)

def Job.paint (j : Job) (moves : Copies) (m : Memory) (seed : ByteArray) (k : Nat) : Memory :=
  m.set! j.dst.region (j.repeatedStores moves seed m[j.dst.region]! k)

/-- Bytes of the declared scalar after assignment converts the literal. -/
def storedBytes (kind : Storage) (n : Scalar.Number) : ByteArray :=
  let ty := Machine.ctype kind
  let bits := Core.intWord (ty.convert n.val)
  kind.assign ⟨ty,ty.convert bits.toNat⟩

def Seed.bytes (seed : Seed) (vars : Vars) (base : Bases) (cells : Slots) (src : Scalar.Place) : Option ByteArray :=
  match seed with
  | .literal kind value => some (storedBytes kind value)
  | .slot ty => (Machine.env vars cells base).bytes src (Storage.named ty)

def Paint.prepare (paint : Paint) (vars : Vars) (s : Slots) (src : Scalar.Place) : Option Slots := do
  let some tmp := paint.temp | return s
  let value ← match paint.seed with
    | .literal kind n => some (Machine.converted (Machine.ctype kind) n.val)
    | .slot _ => Machine.get vars s src
  Machine.set vars s tmp value

def Gate.fillEnter (g : Gate) (paint : Paint) (vars : Vars) (base : Bases) (f : Frame) : Option Frame := do
  let j ← g.fillJob vars f.slots base
  if j.active then
    let buf ← paint.seed.bytes vars base f.slots g.src
    let s ← paint.prepare vars f.slots g.src
    let q := j.clipped
    return ⟨paint.next, ← Machine.put vars s g.index q.stop.toNat, q.paint paint.moves f.heap buf q.count⟩
  return {f with label := if j.first < j.stop then g.header else g.finish}

end Vive.C.Objects.Bulk
