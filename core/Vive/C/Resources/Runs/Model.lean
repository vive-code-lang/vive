-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Metadata

/-! Membership of one sparse slot, under the two encodings of its
occupancy area. The compressed form stores a tag and pairs of
unaligned size_t endpoints. Reads stop at the first intersection
or the first interval starting beyond the queried slot. -/
namespace Vive.C.Resources.Runs

open Metadata (Bytes Order)

structure Interval where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq,Repr

def Interval.contains (a : Interval) (i : Nat) := decide (a.lo.toNat ≤ i ∧ i < a.hi.toNat)

def sorted (runs : List Interval) := runs.Pairwise (fun x y => x.lo.toNat ≤ y.lo.toNat)

structure Offset where
  base : Nat
  scale : Nat
  lane : Nat
  deriving DecidableEq,Repr

def Offset.eval (a : Offset) (i : Nat) := a.base+(a.scale*i+a.lane)*8

structure Pair where
  first : Offset
  stop : Offset
  deriving DecidableEq,Repr

def Pair.read (p : Pair) (order : Order) (bytes : Bytes) (j : Nat) : Interval :=
  ⟨Metadata.read order bytes (p.first.eval j),Metadata.read order bytes (p.stop.eval j)⟩

def Pair.put (p : Pair) (order : Order) (j : Nat) (r : Interval) (bytes : Bytes) :=
  Metadata.write order (Metadata.write order bytes (p.first.eval j) r.lo) (p.stop.eval j) r.hi

def Pair.write (p : Pair) (order : Order) : Nat → List Interval → Bytes → Bytes
  | _,[],bytes => bytes
  | j,x::xs,bytes => p.write order (j+1) xs (p.put order j x bytes)

structure Tag where
  maxRuns : Nat
  extent : Nat
  minimum : Nat
  less : Nat
  deriving DecidableEq,Repr

def Tag.eval (t : Tag) (cap : Nat) (p : Bytes) :=
  if cap ≥ t.extent ∧ (p 0).toNat ≥ t.minimum then (p 0).toNat-t.less else 0

structure Library where
  tag : Tag
  reader : Pair
  writer : Pair
  offset : Nat
  after_ : Nat
  deriving DecidableEq,Repr

def positions : Pair := ⟨⟨1,2,0⟩,⟨1,2,1⟩⟩
def expected : Library := ⟨⟨3,49,2,1⟩,positions,positions,2,1⟩

def scan (at_ : Nat → Interval) (lo hi : Nat) : Nat → Nat → Bool
  | _,0 => false
  | j,n+1 =>
    let r := at_ j
    if r.lo.toNat ≥ hi then false
    else if r.hi.toNat > lo then r.lo.toNat ≤ lo && hi ≤ r.hi.toNat
    else scan at_ lo hi (j+1) n

def Library.has (f : Library) (order : Order) (p : Bytes) (cap i : Nat) : Bool :=
  if i < cap then
    let hi := (i.toUInt64+f.after_.toUInt64).toNat
    let tag := f.tag.eval cap p
    if hi = i then true else if tag = 0 then p i != 0
    else scan (f.reader.read order p) i hi 0 (tag-1)
  else false

def stamp (p : Bytes) (header : UInt8) : Bytes := fun i => if i=0 then header else p i

def Library.write (f : Library) (order : Order) (p : Bytes) (rs : List Interval) :=
  f.writer.write order 0 rs (stamp p (f.offset+rs.length).toUInt8)

end Vive.C.Resources.Runs
