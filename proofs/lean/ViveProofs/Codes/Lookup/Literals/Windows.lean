-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Entry
import ViveProofs.Codes.Lookup.Memory

/-! The straight-line spelling worker reads complete scalar windows.
    Together they cover the input, including any overlapping tail. -/
namespace ViveProofs.Codes.Lookup.Literals
open Vive.Surface.Frame.CodeLookup.Literals
open Vive.Core Reference

def layout (n : Nat) : ByteLayout :=
  if n < 2 then .u8 else if n < 4 then .u16be else if n < 8 then .u32be else .u64be

@[simp] theorem size (n) : (layout n).bytes = width n := by
  unfold layout width
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

private theorem widths (n) : width n = 1 ∨ width n = 2 ∨ width n = 4 ∨ width n = 8 := by
  unfold width
  repeat' first | split | simp

theorem narrow (n) : width n ≤ 8 := by rcases widths n with h|h|h|h <;> omega

theorem fits (h : pos ∈ positions n) : pos + width n ≤ n := by
  have nz : 0 < n := by
    cases n with
    | zero => contradiction
    | succ => omega
  have full : width n ≤ n := by
    unfold width; split <;> first | omega | (split <;> first | omega | (split <;> omega))
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  omega

private theorem covers (h : i < n) : ∃ pos ∈ positions n, pos ≤ i ∧ i < pos + width n := by
  let j := i / width n
  have within : j < count n := by
    unfold j count
    rcases widths n with w|w|w|w <;> rw [w] <;> omega
  refine ⟨min (j * width n) (n - width n),List.mem_map.mpr ⟨j,List.mem_range.mpr within,rfl⟩,?_⟩
  unfold j
  rcases widths n with w|w|w|w <;> rw [w] <;> omega

def part (xs : List UInt8) (pos w : Nat) := (xs.drop pos).take w

theorem value_eq (key : Array UInt8) (pos) :
    value key pos = word (part key.toList pos (width key.size)) := by
  rw [value,Producer.block_eq]
  have small : (part key.toList pos (width key.size)).length ≤ 8 := by
    unfold part
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_left ..) (narrow _)
  simp only [block,Nat.mul_zero,Nat.zero_min,List.drop_zero,Array.toList_extract,List.extract,Nat.add_sub_cancel_left]
  change word ((part key.toList pos (width key.size)).take 8) = _
  rw [List.take_of_length_le small]

theorem read (n) : v.wordAt m pos (layout n) = word (segment m v pos (width n)) := by
  rw [←size]
  have one : layout n = .u8 ∨ layout n = .u16be ∨ layout n = .u32be ∨ layout n = .u64be := by
    unfold layout
    repeat' first | split | simp
  rcases one with h|h|h|h <;> rw [h]
  all_goals
    simp (disch := decide)
      [ByteView.wordAt,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes,
       Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure,segment,Library.Bytes.byte,word,push,
       UInt64.shiftLeft_or,←UInt64.shiftLeft_add,Nat.add_assoc]

def Checks (m : Memory) (v : ByteView) (key : Array UInt8) (pos : Nat) :=
  v.wordAt m pos (layout key.size) = value key pos

theorem part_iff (h : pos ∈ positions key.size) (len : v.length = key.size) :
    Checks m v key pos ↔ part (contents m v) pos (width key.size) = part key.toList pos (width key.size) := by
  have fit := fits h
  rw [Checks,read,←read_segment (by omega),value_eq]
  exact word_iff (by simp [part,len]) (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left ..) (narrow _))

theorem full_iff (len : v.length = key.size) :
    (∀ pos ∈ positions key.size, Checks m v key pos) ↔ contents m v = key.toList := by
  constructor
  · intro h
    apply List.ext_getElem
    · simp [len]
    · intro i l r
      obtain ⟨pos,mem,left,right⟩ := covers (show i < key.size by simpa using r)
      have same := congrArg (fun xs : List UInt8 => xs[i-pos]?) ((part_iff mem len).mp (h pos mem))
      simpa [part,List.getElem?_take,show i-pos < width key.size by omega,show pos+(i-pos)=i by omega,
        List.getElem?_eq_getElem l,List.getElem?_eq_getElem r] using same
  · intro eq pos mem
    exact (part_iff mem len).mpr (by rw [eq])

end ViveProofs.Codes.Lookup.Literals
