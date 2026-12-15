-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.BytePool
import ViveCodeLookup
import Vive.Identifier
import Vive.Core.IR.Declarations

/-! Select a single spelling candidate. A length directory can supply a
    discriminating window paired with the suffix. Larger buckets use a
    sampled directory selecting two windows. Both represent a member by
    its length, tag and byte offset. -/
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
  byLength : Bool := false
  offsetBits : Nat := (longest-width).log2+1

def Shape.shift (s : Shape) := 64 - s.slots.log2
def Shape.dirShift (s : Shape) := 64 - s.directory.log2

def Shape.offsetMask (s : Shape) := (1 <<< s.offsetBits)-1

def Shape.row (s : Shape) (offset tag length : Nat) :=
  (((offset <<< s.tagBits) + tag) <<< s.lengthBits) + length

def attempts := 256

/-- An attempt survives each key when its slot is still free. Discount
    the remaining attempts at that rate, rounding down after each key.
    Stop before building a length directory unlikely to place its rows. -/
def viable (slots free count : Nat) : Bool := Id.run do
  let mut remaining := attempts
  for i in [:count] do
    remaining := remaining * (free-i) / slots
    if remaining == 0 then return false
  return true

/-- Reads beyond the index and the first offset per key. Once the
    spelling words and remaining offset probes exceed both thresholds,
    the estimate is sufficient for either placement. -/
private def extraReads (names : Array Item) (slots words : Nat) := Id.run do
  let enough := 2*names.size
  if words > enough then return words
  let mut counts := Array.replicate slots 0
  let mut reads := words
  for (key,_) in names do
    let i := Packing.index (slots-1) key
    let j := counts[i]! + 1
    if j > 1 then
      reads := reads + j.log2
      if reads > enough then return reads
    counts := counts.set! i j
  return reads

/-- The indexed worker reads the hash bytes and bucket endpoints, an
    offset per candidate, and all stored words of the matching name.
    In a balanced bucket, the j-th node by depth costs 1 + log₂ j
    offset probes. Earlier byte comparisons and the final tag can only
    add work. The direct worker has five dependent reads: its center,
    directory byte, pair of windows, row and complete spelling. Selecting
    by length removes the initial byte read and overlaps the suffix read
    with the directory access. -/
def layouts (names : Array Item) : Option (Nat × Nat × List Shape) := do
  let n := names.size
  let slots := Packing.count n
  guard (slots > 1 && slots ≤ Core.TableSpec.maxCount)
  let mut shortest := Core.TableSpec.maxCount
  let mut longest := 0
  let mut largest := 0
  let mut words := 0
  let mut bytes := 0
  for (key,tag) in names do
    guard (!key.isEmpty)
    bytes := bytes + key.size
    guard (bytes ≤ Core.TableSpec.maxCount)
    shortest := min shortest key.size
    longest := max longest key.size
    largest := max largest tag
    words := words + (key.size + 7) / 8
  let s : Shape :=
    { shortest, longest, width := min 4 (Literals.width shortest), slots, directory := max 2 (slots/2),
      lengthBits := longest.log2+1, tagBits := largest.log2+1 }
  let bound := s.row (bytes-1) largest longest
  guard (bound < 2^64)
  let old := cellBytes (2^(8 * min 8 longest)-1) * words + cellBytes (8*words)*(n+1) +
    cellBytes largest*n + cellBytes n*(slots+1)
  let used := bytes + slots*cellBytes bound
  let budget := old - used
  let sampled := if s.directory ≤ budget then [s] else []
  let count := longest-shortest+1
  -- Price the final key and a bucket of average size halfway through
  -- the assignment before allocating the actual buckets.
  let average := n/count
  if count ≤ budget && viable slots (slots-n+1) 1 && viable slots (slots-(n-average)/2) average then
    return (budget, words, {s with directory:=count,byLength:=true} :: sampled)
  return (budget, words, sampled)

def Shape.sample (s : Shape) (name : Array UInt8) (offset : Nat) :=
  let first := name[offset]!.toUInt64
  if s.width == 1 then first else
    let half := first ||| (name[offset+1]!.toUInt64 <<< 8)
    if s.width == 2 then half else
      half ||| (name[offset+2]!.toUInt64 <<< 16) ||| (name[offset+3]!.toUInt64 <<< 24)

def Shape.bucket (s : Shape) (key : Array UInt8) :=
  if s.byLength then key.size-s.shortest else
  let v := s.sample key ((key.size-s.width)/2) + key.size.toUInt64
  ((v*factor) >>> s.dirShift.toUInt64).toNat

/-- Equal lengths use a single offset. Its low bits give the position
    within the key. The high bits supply more placements for short keys. -/
def Shape.selector (s : Shape) (bits size trial : Nat) :=
  if !s.byLength || bits == 0 then trial else
  let count := size-s.width+1
  (trial%count) ||| ((trial/count) <<< bits)

private def Shape.term (s : Shape) (mask salt : Nat) (key : Array UInt8) :=
  let last := key.size-s.width
  if s.byLength then
    s.sample key (salt &&& mask) + 8*s.sample key last
  else
    let left := s.sample key (last*(salt%16)/16)
    let right := s.sample key (last-last*(salt/16)/16)
    left + 211*right + key.size.toUInt64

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
  spellings : Array Item

private structure Placement where
  selectors : Array Nat
  positions : Array Nat
  marks : Array Nat
  stamp : Nat := 1

/-- A zero mark commits a slot. Other marks reserve it only for the
    matching trial, so a collision needs no rollback. -/
@[specialize] private def Placement.reserve (p : Placement) (indices : List Nat)
    (slot : Nat → Nat) : Bool × Placement :=
  match indices with
  | [] => (true,p)
  | index :: rest =>
    let j := slot index
    let mark := p.marks[j]!
    if mark == 0 || mark == p.stamp then (false,p) else
    let next := {p with marks := p.marks.set! j p.stamp, positions := p.positions.set! index j}
    Placement.reserve next rest slot

private def Placement.commit (p : Placement) (indices : List Nat) (i salt : Nat) : Placement :=
  let ⟨selectors,positions,marks,stamp⟩ := p
  let committed := indices.foldl (fun out index => out.set! positions[index]! 0) marks
  {selectors := selectors.set! i salt, positions, marks := committed, stamp}

private def assign? (names : Array Item) (s : Shape) (buckets order : Array (List Nat))
    (endpoints : Option (Array UInt64)) : Option Image := do
  let shift := s.shift.toUInt64
  let mask := s.offsetMask
  let empty : Placement :=
    {selectors := Array.replicate s.directory 0, positions := Array.replicate names.size 0,
     marks := Array.replicate s.slots 1}
  let placed ← order.foldlM (fun p group => group.foldlM (bucket? shift mask) p) empty
  let mut offset := 0
  let mut rows := Array.replicate s.slots 0
  for i in [:names.size] do
    let (key,tag) := names[i]!
    rows := rows.set! placed.positions[i]! (s.row offset tag key.size)
    offset := offset + key.size
  return ⟨s,placed.selectors,rows,names⟩
where
  bucket? (shift : UInt64) (mask : Nat) (p : Placement) (i : Nat) : Option Placement :=
    let indices := buckets[i]!
    let size := i+s.shortest
    let rec search (trial : Nat) (p : Placement) : Option Placement :=
      if trial < attempts then
        let salt := s.selector s.offsetBits size trial
        let p := {p with stamp := p.stamp+1}
        let (found,next) := p.reserve indices fun index =>
          let term := match endpoints with
            | some terms => terms[index]!
            | none => s.term mask salt names[index]!.1
          (((term + salt.toUInt64)*factor) >>> shift).toNat
        if found then some (next.commit indices i salt)
        else search (trial+1) next
      else none
    termination_by attempts - trial
    search 0 p

/-- Displacements cannot separate identical terms within one length. -/
private def endpoints? (names : Array Item) (s : Shape) (buckets : Array (List Nat)) : Option (Array UInt64) := do
  -- A single length already gives a constant selector and window.
  guard (s.shortest != s.longest)
  let terms := names.map fun (key,_) => s.term 0 0 key
  guard (buckets.all fun indices => allDistinct (indices.map (terms[·]!)))
  return terms

/-- Assign the largest buckets first, using a counting sort. -/
def place? (names : Array Item) (s : Shape) : Option Image := do
  let mut signatures : Std.HashSet (Array UInt64) := {}
  let mut buckets : Array (List Nat) := Array.replicate s.directory []
  for i in [:names.size] do
    let (key,_) := names[i]!
    if !s.byLength && key.size-s.width > 16*s.width then
      let (duplicate,next) := signatures.containsThenInsert (s.signature key)
      guard (!duplicate)
      signatures := next
    buckets := buckets.modify (s.bucket key) (i :: ·)
  let counts := buckets.map List.length
  let largest := counts.foldl max 0
  let mut order := Array.replicate (largest+1) []
  for i in [:buckets.size] do
    let count := counts[i]!
    if count > 0 then order := order.modify (largest-count) (i :: ·)
  if s.byLength then
    -- The last bucket of each size has the fewest free slots.
    let mut free := s.slots
    for i in [:order.size] do
      let count := largest-i
      let num := order[i]!.length
      if num > 0 then
        free := free - num*count
        guard (viable s.slots (free+count) count)
    -- A fixed prefix overlaps both key reads with the directory access.
    if let some terms := endpoints? names s buckets then
      let fixed := {s with offsetBits:=0}
      if let some image := assign? names fixed buckets order (some terms) then return image
  assign? names s buckets order none

def Image.selectorBound (t : Image) := t.selectors.foldl max 0

def generate? (names : Array Item) : Option Image := do
  let (budget, words, shapes) ← layouts names
  let reads := Thunk.mk fun _ => extraReads names (Packing.count names.size) words
  shapes.findSome? fun shape => do
    let cost := if shape.byLength then names.size else 2*names.size
    guard (words > cost || reads.get > cost)
    let image ← place? names shape
    guard (shape.directory * cellBytes image.selectorBound ≤ budget)
    return image

/-- Visit each byte once in spelling order. -/
@[inline] def Image.foldBytes (t : Image) (emit : α → UInt8 → α) (init : α) :=
  t.spellings.foldl (fun data (key,_) => key.foldl emit data) init

def Image.literal (t : Image) :=
  (t.foldBytes BytePool.appendByte "b\"").push '"'

def Image.render (t : Image) (group : String) :=
  Packing.table group "selectors" t.selectors t.selectorBound ++
  Packing.table group "rows" t.rows (t.rows.foldl max 0) ++
  #[s!"table {group}_names u8", "  " ++ t.literal]

def Shape.parameters (s : Shape) :=
  let layout := if s.width == 1 then "u8" else s!"u{8*s.width}le"
  (if s.byLength then "true" else "false") :: layout :: toString factor :: [s.offsetMask,s.shortest,s.longest,s.width,s.dirShift,s.shift,2^s.lengthBits-1,
    s.lengthBits+s.tagBits,s.lengthBits,2^s.tagBits-1].map toString

end Vive.Surface.Frame.CodeLookup.Single
