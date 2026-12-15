-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.State
import Vive.C.Copying.Range

namespace Vive.C.Objects.Bulk

/-- A contiguous transfer between two descriptors of the same element
    width. The cursor and exclusive limit are measured in elements. -/
structure Job where
  src : View
  dst : View
  first : UInt64
  stop : UInt64
  width : Nat

namespace Job

def count (j : Job) := j.stop.toNat - j.first.toNat
def size (j : Job) := j.count * j.width
def index (j : Job) (k : Nat) := (j.first.toNat+k).toUInt64
def pos (j : Job) (v : View) := v.start.toNat + j.first.toNat*j.width
def address (j : Job) (base : Machine.Bases) (v : View) := (base v.region).toNat + j.pos v

def accepts (j : Job) (base : Machine.Bases) :=
  Copying.fits (2^64-1) j.dst.length.toNat j.src.length.toNat j.first.toNat j.stop.toNat j.width &&
    decide (j.address base j.src+j.size ≤ j.address base j.dst ∨ j.address base j.dst+j.size ≤ j.address base j.src)

def output (j : Job) (m : Memory) (k : Nat) : ByteArray :=
  memcpy m[j.src.region]! m[j.dst.region]! (j.pos j.src) (j.pos j.dst) (k*j.width)

def «prefix» (j : Job) (m : Memory) (k : Nat) : Memory :=
  m.set! j.dst.region (j.output m k)

def row (j : Job) (m : Memory) (i : UInt64) :=
  memcpy (j.output m j.count) (buffer j.width (fun _ => 0))
    (j.dst.position i j.width).toNat 0 j.width

structure Extent (j : Job) (m : Memory) (v : View) : Prop where
  region : v.region < m.size
  limit : j.stop ≤ v.length
  room : j.pos v+j.size ≤ m[v.region]!.size
  bound : m[v.region]!.size < 2^64

structure Fits (j : Job) (m : Memory) : Prop where
  nonempty : j.first < j.stop
  source : j.Extent m j.src
  target : j.Extent m j.dst
  apart : j.src.region = j.dst.region →
    j.pos j.src+j.size ≤ j.pos j.dst ∨ j.pos j.dst+j.size ≤ j.pos j.src

end Job
end Vive.C.Objects.Bulk
