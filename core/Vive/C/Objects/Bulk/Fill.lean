-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Job
import Vive.C.Objects.Bulk.Syntax

namespace Vive.C.Objects.Bulk
open Machine (Bases Vars Slots Frame)

def Gate.fillJob (g : Gate) (vars : Vars) (cells : Slots) (base : Bases) : Option Job := do
  let env := Machine.env vars cells base
  let dst ← Machine.descriptor vars cells g.dst
  return ⟨dst,dst,← env.word (.load (.outer g.index)),← env.word g.limit,g.width⟩

abbrev Job.fitted (j : Job) :=
  Copying.fits (2^64-1) j.dst.length.toNat j.dst.length.toNat j.first.toNat j.stop.toNat j.width

def Job.fillByte (j : Job) (fold : Bool) (buf : ByteArray) : Option UInt8 := do
  guard j.fitted
  let b := buf[0]!
  guard (fold && (List.range j.width).all (fun i => buf[i]! == b))
  return b

def Job.repeated (j : Job) (b : UInt8) : ByteArray := ⟨Array.replicate j.size b⟩

def Job.fillOutput (j : Job) (m : Memory) (b : UInt8) (k : Nat) :=
  memcpy (j.repeated b) m[j.dst.region]! 0 (j.pos j.dst) (k*j.width)

def Job.fill (j : Job) (m : Memory) (b : UInt8) (k : Nat) :=
  m.set! j.dst.region (j.fillOutput m b k)

structure Job.FillFits (j : Job) (m : Memory) : Prop where
  nonempty : j.first < j.stop
  target : j.Extent m j.dst

/-- The compiler may decline to fold the uniformity comparison even
    when the bytes are equal. Both choices enter the same worker. -/
def Gate.fillEnter (g : Gate) (ty : String) (fold : Bool) (vars : Vars) (base : Bases) (f : Frame) : Option Frame := do
  let buf ← (Machine.env vars f.slots base).bytes g.src (Storage.named ty)
  let j ← g.fillJob vars f.slots base
  if let some b := j.fillByte fold buf then
    return ⟨g.finish, ← Machine.put vars f.slots g.index j.stop.toNat, j.fill f.heap b j.count⟩
  return {f with label := g.header}

/-- The C loop stores the private typed seed with memcpy once per
    element in increasing order. Offsets are in bytes after the gate. -/
def Job.repeatedStores (j : Job) (src dst : ByteArray) : Nat → ByteArray
  | 0 => dst
  | k+1 => memcpy src (j.repeatedStores src dst k) 0 (j.pos j.dst + k*j.width) j.width

def Job.paint (j : Job) (m : Memory) (seed : ByteArray) (k : Nat) : Memory :=
  m.set! j.dst.region (j.repeatedStores seed m[j.dst.region]! k)

def Gate.fixedEnter (g : Gate) (kind : Storage) (seed : Scalar.Number) (vars : Vars) (base : Bases) (f : Frame) : Option Frame := do
  let j ← g.fillJob vars f.slots base
  if j.fitted then
    return ⟨g.finish, ← Machine.put vars f.slots g.index j.stop.toNat, j.paint f.heap (kind.assign seed) j.count⟩
  return {f with label := g.header}

end Vive.C.Objects.Bulk
