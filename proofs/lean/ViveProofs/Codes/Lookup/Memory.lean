-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Pieces
import Vive.Core.Reference.Library.Bytes.Model

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

/-- Bytes of the actual Reference window, starting at its region offset. -/
def segment (m : Memory) (v : ByteView) (i n : Nat) : List UInt8 :=
  (List.range' i n).map (Library.Bytes.byte m v)

def contents (m : Memory) (v : ByteView) := segment m v 0 v.length

@[simp] theorem contents_length : (contents m v).length = v.length := by simp [contents,segment]

theorem contents_at (h : i < v.length) : (contents m v)[i]! = Library.Bytes.byte m v i := by
  rw [getElem!_pos _ _ (by simpa using h)]
  simp [contents,segment]

theorem read_segment (h : i + n ≤ v.length) :
    ((contents m v).drop i).take n = segment m v i n := by
  apply List.ext_getElem
  · simp [segment]; omega
  · intro j _ _
    simp [contents,segment]

/-- Assemble the bytes selected by a list or a Reference view. -/
@[inline] def loadLanes (at_ : Nat → UInt8) (layout : ByteLayout) : UInt64 := Id.run do
  let mut value := (at_ 0).toUInt64 <<< (layout.shiftAt 0).toUInt64
  for lane in [1:layout.bytes] do
    value := value ||| ((at_ lane).toUInt64 <<< (layout.shiftAt lane).toUInt64)
  return value

private theorem exchange (a b c : UInt64) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [←UInt64.or_assoc,UInt64.or_comm a b,UInt64.or_assoc]

private theorem lanes (at_ : Nat → UInt8) (layout : ByteLayout) :
    let cells := (List.range' 0 layout.bytes).map at_
    loadLanes at_ layout = word (if layout.bigEndian then cells else cells.reverse) := by
  cases layout <;>
    simp [loadLanes,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes,
      Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure,word,push,
      UInt64.shiftLeft_or,←UInt64.shiftLeft_add,Nat.add_assoc]
  all_goals simp only [UInt64.or_assoc,exchange,UInt64.or_comm]

private theorem assembled (m : Memory) (v : ByteView) (i : Nat) (layout : ByteLayout)
    (same : ∀ k < layout.bytes, at_ k = Library.Bytes.byte m v (i+k)) :
    loadLanes at_ layout = word (if layout.bigEndian then segment m v i layout.bytes
      else (segment m v i layout.bytes).reverse) := by
  have cells : (List.range' 0 layout.bytes).map at_ = segment m v i layout.bytes := by
    rw [←List.range_eq_range',segment,List.range'_eq_map_range,List.map_map]
    exact List.map_congr_left fun k in_ => same k (List.mem_range.mp in_)
  rw [←cells]
  exact lanes at_ layout

/-- The scalar layout determines the significance of each byte in the
    Reference window. -/
theorem word_load (m : Memory) (v : ByteView) (i : Nat) (layout : ByteLayout) :
    v.wordAt m i layout = word (if layout.bigEndian then segment m v i layout.bytes
      else (segment m v i layout.bytes).reverse) := by
  change loadLanes (fun k => m.regions[v.region]![v.start+i+k]!) layout = _
  exact assembled m v i layout fun _ _ => by simp [Library.Bytes.byte,Nat.add_assoc]

/-- Lane equality suffices to transfer a scalar read to a Reference view. -/
theorem same_load (m : Memory) (v : ByteView) (i : Nat) (layout : ByteLayout)
    (same : ∀ k < layout.bytes, at_ k = Library.Bytes.byte m v (i+k)) :
    loadLanes at_ layout = v.wordAt m i layout :=
  (assembled m v i layout same).trans (word_load m v i layout).symm

theorem wide (m : Memory) (v : ByteView) (i : Nat) :
    v.wordAt m i .u64be = word (segment m v i 8) := word_load ..

end ViveProofs.Codes.Lookup
