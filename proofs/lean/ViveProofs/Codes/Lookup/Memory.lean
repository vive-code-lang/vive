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

theorem wide (m : Memory) (v : ByteView) (i : Nat) :
    v.wordAt m i .u64be = word (segment m v i 8) := by
  simp (disch := decide) [ByteView.wordAt,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes,
    Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure,segment,Library.Bytes.byte,word,push,
    UInt64.shiftLeft_or, ← UInt64.shiftLeft_add, Nat.add_assoc]

end ViveProofs.Codes.Lookup
