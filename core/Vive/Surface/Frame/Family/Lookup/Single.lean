-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveCodeLookup
import Vive.Core.IR.Declarations

/-! A bounded spelling lookup. Hash the middle window to a directory byte.
    Its nibbles select two windows measured from either end. The second
    hash names one row containing a length, a tag and a byte offset. -/
namespace Vive.Surface.Frame.CodeLookup.Single
open Packing (Item cellBytes)

def factor : UInt64 := 0x9e3779b97f4a7c15

structure Shape where
  shortest : Nat
  longest : Nat
  width : Nat
  slots : Nat
  directory : Nat
  lengthBits : Nat
  tagBits : Nat

def Shape.shift (s : Shape) := 64 - s.slots.log2
def Shape.dirShift (s : Shape) := 64 - s.directory.log2

def Shape.row (s : Shape) (offset tag length : Nat) :=
  (((offset <<< s.tagBits) + tag) <<< s.lengthBits) + length

/-- The indexed worker reads the hash bytes and bucket endpoints, an
    offset per candidate, and all stored words of the matching name.
    In a balanced bucket, the j-th node by depth costs 1 + log₂ j
    offset probes. Earlier byte comparisons and the final tag can only
    add work. The direct worker has five dependent reads: its center,
    directory byte, pair of windows, row and complete spelling. -/
def price (names : Array Item) : Option Shape := do
  let n := names.size
  let slots := Packing.count n
  guard (slots > 1 && slots ≤ Core.TableSpec.maxCount)
  let mut counts := Array.replicate slots 0
  let mut shortest := Core.TableSpec.maxCount
  let mut longest := 0
  let mut largest := 0
  let mut words := 0
  let mut bytes := 0
  let mut offsets := 0
  for (key,tag) in names do
    guard (!key.isEmpty)
    bytes := bytes + key.size
    guard (bytes ≤ Core.TableSpec.maxCount)
    shortest := min shortest key.size
    longest := max longest key.size
    largest := max largest tag
    words := words + (key.size + 7) / 8
    let i := Packing.index (slots-1) key
    let j := counts[i]! + 1
    counts := counts.set! i j
    offsets := offsets + 1 + j.log2
  guard (2*n + offsets + words > 5*n)
  let s : Shape := ⟨shortest,longest,min 4 (Literals.width shortest),slots,max 2 (slots/2),
    longest.log2+1,largest.log2+1⟩
  let bound := s.row (bytes-1) largest longest
  guard (bound < 2^64)
  let old := cellBytes (2^(8 * min 8 longest)-1) * words + cellBytes (8*words)*(n+1) +
    cellBytes largest*n + cellBytes n*(slots+1)
  guard (bytes + s.directory + slots*cellBytes bound ≤ old)
  return s

def Shape.sample (s : Shape) (name : Array UInt8) (offset : Nat) :=
  let first := name[offset]!.toUInt64
  if s.width == 1 then first else
    let half := first ||| (name[offset+1]!.toUInt64 <<< 8)
    if s.width == 2 then half else
      half ||| (name[offset+2]!.toUInt64 <<< 16) ||| (name[offset+3]!.toUInt64 <<< 24)

def Shape.bucket (s : Shape) (key : Array UInt8) :=
  let v := s.sample key ((key.size-s.width)/2) + key.size.toUInt64
  ((v*factor) >>> s.dirShift.toUInt64).toNat

def Shape.position (s : Shape) (salt : Nat) (key : Array UInt8) :=
  let last := key.size-s.width
  let left := s.sample key (last*(salt%16)/16)
  let right := s.sample key (last-last*(salt/16)/16)
  let v := left + 211*right + key.size.toUInt64 + salt.toUInt64
  ((v*factor) >>> s.shift.toUInt64).toNat

/-- The two grids cover every byte when their step is at most the
    window width. For a longer key, check the possible samples once.
    Identical signatures cannot be separated by a directory byte. -/
private def Shape.signature (s : Shape) (key : Array UInt8) := Id.run do
  let last := key.size-s.width
  let mut out := #[key.size.toUInt64]
  for i in [:16] do
    let delta := last*i/16
    out := (out.push (s.sample key delta)).push (s.sample key (last-delta))
  return out

structure Image where
  shape : Shape
  selectors : Array Nat
  rows : Array Nat
  bytes : Array Nat

/-- Assign the largest buckets first, using a counting sort. Each
    directory byte costs at most 256 trials, each linear in its bucket.
    On conflict, undo only the positions assigned by the trial. A
    zero row is vacant because all declared spellings are nonempty. -/
def generate? (names : Array Item) : Option Image := do
  let s ← price names
  let mut signatures : Std.HashSet (Array UInt64) := {}
  let mut buckets : Array (List Item) := Array.replicate s.directory []
  let mut bytes := #[]
  for (key,tag) in names do
    if key.size-s.width > 16*s.width then
      let sig := s.signature key
      guard (!signatures.contains sig)
      signatures := signatures.insert sig
    let row := s.row bytes.size tag key.size
    buckets := buckets.modify (s.bucket key) ((key,row) :: ·)
    for b in key do bytes := bytes.push b.toNat
  let mut order := Array.replicate (names.size+1) []
  for i in [:buckets.size] do
    let count := buckets[i]!.length
    if count > 0 then order := order.modify (names.size-count) (i :: ·)
  let mut selectors := Array.replicate s.directory 0
  let mut rows := Array.replicate s.slots 0
  for group in order do
    for i in group do
      let mut assigned := false
      for salt in [:256] do
        let mut undo := []
        assigned := true
        for (key,row) in buckets[i]! do
          let j := s.position salt key
          if rows[j]! != 0 then
            assigned := false
            break
          rows := rows.set! j row
          undo := j :: undo
        if assigned then
          selectors := selectors.set! i salt
          break
        for j in undo do rows := rows.set! j 0
      guard assigned
  return ⟨s,selectors,rows,bytes⟩

def Image.render (t : Image) (group : String) :=
  Packing.table group "selectors" t.selectors.toList 255 ++
  Packing.table group "rows" t.rows.toList (t.rows.foldl max 0) ++
  Packing.table group "names" t.bytes.toList 255

def Shape.parameters (s : Shape) :=
  let layout := if s.width == 1 then "u8" else s!"u{8*s.width}le"
  layout :: toString factor :: [s.shortest,s.longest,s.width,s.dirShift,s.shift,2^s.lengthBits-1,
    s.lengthBits+s.tagBits,s.lengthBits,2^s.tagBits-1].map toString

end Vive.Surface.Frame.CodeLookup.Single
