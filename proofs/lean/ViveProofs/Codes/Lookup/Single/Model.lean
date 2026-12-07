-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup.Single
import ViveProofs.Codes.Lookup.Literals.Rows

/-! Model the checked worker on a list of input bytes. The directory
    and row contents are arbitrary. Checking the declared hits and
    the spelling in each occupied row extends coverage to every miss. -/
namespace ViveProofs.Codes.Lookup.Single

open Vive.Core Reference
open Vive.Surface.Frame.CodeLookup.Packing (Item)
open Vive.Surface.Frame.CodeLookup.Single (Shape factor)

structure Layout (p : Checked) (byLength : Bool) where
  shape : Shape
  factor : UInt64
  selectors : Table p
  rows : Table p
  names : Table p

def Layout.window (t : Layout p byLength) : ByteLayout :=
  if t.shape.width == 1 then .u8 else if t.shape.width == 2 then .u16le else .u32le

def octets (xs : List UInt8) (pos : Nat) (l : ByteLayout) : UInt64 := Id.run do
  let mut value := xs[pos]!.toUInt64 <<< (l.shiftAt 0).toUInt64
  for lane in [1:l.bytes] do
    value := value ||| (xs[pos+lane]!.toUInt64 <<< (l.shiftAt lane).toUInt64)
  return value

theorem octets_eq (a : Input) (h : j+l.bytes ≤ a.len) :
    octets a.data j l = a.view.wordAt a.mem j l := by
  change j+l.bytes ≤ a.view.length at h
  have lane (i : Nat) (inside : i < l.bytes) :
      a.data[j+i]! = a.mem.regions[a.view.region]![a.view.start+j+i]! := by
    unfold Input.data
    rw [contents_at (by omega)]
    simp [Library.Bytes.byte,Nat.add_assoc]
  have first := lane 0 (by cases l <;> decide)
  simp only [Nat.add_zero] at first
  have lane_ (i : Nat) (inside : i < l.bytes) :
      a.data[j+i]?.getD default = a.mem.regions[a.view.region]![a.view.start+j+i]! := by
    simpa using lane i inside
  cases l <;>
    simp (disch := decide) [octets,ByteView.wordAt,ByteLayout.bytes,
      Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure,first,lane_]

def read (xs : List UInt8) (pos : UInt64) (l : ByteLayout) :=
  if pos.toNat + l.bytes ≤ xs.length then some (octets xs pos.toNat l) else none

def Layout.minLen (t : Layout p byLength) := t.shape.shortest.toUInt64
def Layout.maxLen (t : Layout p byLength) := t.shape.longest.toUInt64
def Layout.last (t : Layout p byLength) (n : UInt64) := n - t.shape.width.toUInt64
def Layout.bucket (t : Layout p byLength) (n x : UInt64) := ((n+x)*t.factor) >>> (t.shape.dirShift.toUInt64 % 64)
def left (last salt : UInt64) := (last * (salt &&& 15)) >>> 4
def right (last salt : UInt64) := last - ((last * (salt >>> 4)) >>> 4)
def Layout.firstWindow (t : Layout p byLength) (last salt : UInt64) :=
  if byLength then salt &&& t.shape.offsetMask.toUInt64 else left last salt
def Layout.secondWindow (_t : Layout p byLength) (last salt : UInt64) :=
  if byLength then last else right last salt
def Layout.mix (_t : Layout p byLength) (n salt x y : UInt64) :=
  if byLength then x + 8*y + salt else x + 211*y + n + salt
def Layout.index (t : Layout p byLength) (n salt x y : UInt64) :=
  (t.mix n salt x y*t.factor) >>> (t.shape.shift.toUInt64 % 64)
def Layout.sizeMask (t : Layout p byLength) := (2^t.shape.lengthBits-1).toUInt64
def Layout.offsetShift (t : Layout p byLength) := (t.shape.lengthBits+t.shape.tagBits).toUInt64
def Layout.tagMask (t : Layout p byLength) := (2^t.shape.tagBits-1).toUInt64
def Layout.size (t : Layout p byLength) (row : UInt64) := row &&& t.sizeMask
def Layout.start (t : Layout p byLength) (row : UInt64) := row >>> (t.offsetShift % 64)
def Layout.tag (t : Layout p byLength) (row : UInt64) := (row >>> (t.shape.lengthBits.toUInt64 % 64)) &&& t.tagMask

def Layout.select? (t : Layout p byLength) (xs : List UInt8) : Option UInt64 := do
  let n := xs.length.toUInt64
  unless (t.minLen ≤ n && n ≤ t.maxLen) do none
  if byLength then t.selectors.words[(n-t.minLen).toNat]?
  else do
    let x ← read xs (t.last n >>> 1) t.window
    t.selectors.words[(t.bucket n x).toNat]?

def Layout.probe? (t : Layout p byLength) (xs : List UInt8) (salt : UInt64) : Option UInt64 := do
  let n := xs.length.toUInt64
  let x ← read xs (t.firstWindow (t.last n) salt) t.window
  let y ← read xs (t.secondWindow (t.last n) salt) t.window
  t.rows.words[(t.index n salt x y).toNat]?

def Layout.suffix (t : Layout p byLength) (row : UInt64) (xs : List UInt8) (i : Nat) :=
  ∀ j < xs.length, i ≤ j → t.names.words[(t.start row).toNat+j]? = some xs[j]!.toUInt64

instance : Decidable (Layout.suffix t row xs i) := by
  let bytes := xs.toArray
  apply decidable_of_iff (∀ j < bytes.size, i ≤ j → t.names.words[(t.start row).toNat+j]? = some bytes[j]!.toUInt64)
  simp [Layout.suffix,bytes,getElem!_def]

def Layout.answer (t : Layout p byLength) (row : UInt64) (xs : List UInt8) :=
  if (t.size row).toNat = xs.length ∧ t.suffix row xs 0 then some (t.tag row) else none

def Layout.find? (t : Layout p byLength) (xs : List UInt8) : Option UInt64 := do
  let salt ← t.select? xs
  let row ← t.probe? xs salt
  t.answer row xs

def Layout.payload (t : Layout p byLength) (row : UInt64) :=
  (List.range (t.size row).toNat).map fun j => t.names.words[(t.start row).toNat+j]!.toUInt8

theorem Layout.payload_eq (len : (t.size row).toNat = xs.length) (matching : t.suffix row xs 0) :
    Layout.payload t row = xs := by
  unfold Layout.payload
  rw [len]
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have cell := matching i hi (Nat.zero_le _)
    simp only [List.getElem_map,List.getElem_range]
    rw [getElem!_pos xs i hi] at cell
    simp [getElem!_def,cell]

def Layout.bounded (t : Layout p byLength) := ∀ row ∈ t.rows.words.toList,
  (t.start row).toNat + (t.size row).toNat < UInt64.size

instance : Decidable (Layout.bounded t) := by unfold Layout.bounded; infer_instance

def Layout.agrees (t : Layout p byLength) (keys : Array Item) (packed := Producer.generated keys) :=
  t.minLen ≠ 0 ∧
  (∀ it ∈ keys.toList, t.find? it.1.toList = some it.2.toUInt64) ∧
  ∀ row ∈ t.rows.words.toList, (t.size row).toNat ≠ 0 →
    query packed (t.payload row) = some (t.tag row)

instance : Decidable (Layout.agrees t keys packed) := by unfold Layout.agrees; infer_instance

theorem Layout.member (h : t.probe? xs salt = some row) : row ∈ (Layout.rows t).words.toList := by
  unfold Layout.probe? at h
  simp only [bind,Option.bind_eq_some] at h
  obtain ⟨x,_,y,_,row_⟩ := h
  exact List.mem_of_getElem? (by simpa using row_)

theorem Layout.equiv (ok : Layout.agrees t keys)
    (old : Literals.ResultFor xs keys.toList (query (Producer.generated keys) xs)) :
    t.find? xs = query (Producer.generated keys) xs := by
  cases found : t.find? xs with
  | none =>
    symm
    apply old.miss
    intro item mem eq
    have hit := ok.2.1 item mem
    rw [eq,found] at hit
    contradiction
  | some tag =>
    simp only [Layout.find?,bind,Option.bind_eq_some] at found
    obtain ⟨salt,select_,row,probe,tag_⟩ := found
    have nonempty : xs.length ≠ 0 := by
      intro empty
      have : ¬ t.minLen ≤ 0 := by simpa using ok.1
      simp [Layout.select?,empty,this,guard] at select_
    unfold Layout.answer at tag_
    split at tag_
    · rename_i match_
      have yes := ok.2.2 row (Layout.member probe) (match_.1 ▸ nonempty)
      rw [Layout.payload_eq match_.1 match_.2,tag_] at yes
      exact yes.symm
    · contradiction

end ViveProofs.Codes.Lookup.Single
