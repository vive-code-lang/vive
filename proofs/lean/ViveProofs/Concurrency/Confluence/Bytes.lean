-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Primitive

/-! Field updates commute when their overlapping bytes agree.
    The check compares the bytes in physical order under each
    instruction's declared layout and endianness. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference

def Field.start (x : Field) := x.view.start + x.index

def Field.lane (x : Field) (i : Nat) := (x.value >>> (x.layout.shiftAt i).toUInt64).toUInt8

def Field.compatible (x y : Field) :=
  x.view.region = y.view.region → ∀ i : Fin x.layout.bytes, ∀ j : Fin y.layout.bytes,
    x.start + i.val = y.start + j.val → x.lane i.val = y.lane j.val

instance (x y : Field) : Decidable (x.compatible y) := by unfold Field.compatible; infer_instance

def Field.disjoint (x y : Field) :=
  x.view.region ≠ y.view.region ∨ x.start + x.layout.bytes ≤ y.start ∨ y.start + y.layout.bytes ≤ x.start

theorem Field.compatible_of_disjoint {x y : Field} (free : x.disjoint y) : x.compatible y := by
  intro reg i j addr
  rcases free with other | apart
  · exact (other reg).elim
  · omega

private def Field.region (x : Field) (data : ByteArray) := CopyBytes.writeBytes data x.start x.lane x.layout.bytes

private def paint (start n : Nat) (lane : Nat → UInt8) (i : Nat) (b : UInt8) :=
  if start ≤ i ∧ i < start+n then lane (i-start) else b

private theorem updated [Inhabited α] (arr : Array α) (f : α → α) (pos idx : Nat) :
    (arr.set! pos (f arr[pos]!))[idx]? = arr[idx]?.map fun old => if pos = idx then f old else old := by
  by_cases at_ : pos = idx
  · subst idx
    by_cases room : pos < arr.size
    · simp [room,Array.set!_eq_setIfInBounds,getElem!_pos arr pos room,getElem?_pos arr pos room]
    · simp [room,Array.set!_eq_setIfInBounds,getElem?_neg arr pos room]
  · simp [at_,Array.set!_eq_setIfInBounds]

private theorem bytes (data : ByteArray) (start : Nat) (lane : Nat → UInt8) (n j : Nat) :
    (CopyBytes.writeBytes data start lane n).data[j]? = data.data[j]?.map (paint start n lane j) := by
  induction n with
  | zero =>
    have id_ : paint start 0 lane j = id := by funext b; unfold paint; rw [if_neg (by omega)]; rfl
    simp [CopyBytes.writeBytes,id_]
  | succ n ih =>
    have set := updated (CopyBytes.writeBytes data start lane n).data (fun _ => lane n) (start+n) j
    rw [CopyBytes.writeBytes]
    change ((CopyBytes.writeBytes data start lane n).data.set! (start+n) (lane n))[j]? = _
    rw [set,ih]
    cases data.data[j]? with
    | none => rfl
    | some v =>
      simp only [Option.map,paint]
      by_cases last : start+n = j
      · subst j
        simp [Nat.add_sub_cancel_left]
      · have equivalent : (start ≤ j ∧ j < start+(n+1)) = (start ≤ j ∧ j < start+n) := propext (by omega)
        simp only [if_neg last,equivalent]

private theorem commuteBytes {x y : Field} (same : x.view.region = y.view.region)
    (ok : x.compatible y) (offset : Nat) (old : UInt8) :
    paint x.start x.layout.bytes x.lane offset (paint y.start y.layout.bytes y.lane offset old) =
      paint y.start y.layout.bytes y.lane offset (paint x.start x.layout.bytes x.lane offset old) := by
  unfold paint
  by_cases a : x.start ≤ offset ∧ offset < x.start + x.layout.bytes
  · by_cases b : y.start ≤ offset ∧ offset < y.start + y.layout.bytes
    · simp only [if_pos a,if_pos b]
      exact ok same ⟨offset-x.start,by omega⟩ ⟨offset-y.start,by omega⟩ (by dsimp; omega)
    · simp [b]
  · simp [a]

private theorem byteExt {a b : ByteArray} (eq : a.data = b.data) : a = b := by cases a; cases b; cases eq; rfl

private theorem commuteRegion {x y : Field} (same : x.view.region = y.view.region)
    (ok : x.compatible y) (data : ByteArray) : x.region (y.region data) = y.region (x.region data) := by
  apply byteExt
  apply Array.ext_getElem?
  intro i
  simp only [Field.region,bytes]
  cases data.data[i]? with
  | none => rfl
  | some v => exact congrArg some (commuteBytes same ok i v)

private theorem regions (x : Field) (r : Nat) (m : Memory) :
    (x.apply m).regions[r]? = m.regions[r]?.map fun old => if x.view.region = r then x.region old else old := by
  change (x.view.region.set m.regions (x.region m.regions[x.view.region]!))[r]? = _
  cases tag : x.view.region with
  | stored id => simpa [ByteRegion.set] using updated m.regions x.region id r
  | immutable data => simp [ByteRegion.set]

theorem Field.commute {x y : Field} (ok : x.compatible y) (m : Memory) : x.apply (y.apply m) = y.apply (x.apply m) := by
  have eq : (x.apply (y.apply m)).regions = (y.apply (x.apply m)).regions := by
    apply Array.ext_getElem?
    intro i
    simp only [regions]
    cases m.regions[i]? with
    | none => rfl
    | some data =>
      by_cases a : x.view.region = i
      · by_cases b : y.view.region = i
        · simp only [Option.map,if_pos a,if_pos b]
          rw [commuteRegion (a.trans b.symm) ok]
        · simp [b]
      · simp [a]
  exact congrArg (fun r => {m with regions := r}) eq

@[simp] theorem Field.size (x : Field) (m : Memory) : (x.apply m).regions.size = m.regions.size := by
  simp [Field.apply,RepeatedStores.writeField,ByteRegion.modify]

private theorem Field.missing (x : Field) (absent : ¬x.view.region.valid m.regions) : x.apply m = m := by
  cases tag : x.view.region with
  | immutable _ => simp [tag,ByteRegion.valid] at absent
  | stored id =>
    have missing : ¬id < m.regions.size := by simpa [tag,ByteRegion.valid] using absent
    simp [Field.apply,RepeatedStores.writeField,ByteRegion.modify,tag,ByteRegion.set,Array.set!_eq_setIfInBounds,
      Array.setIfInBounds,missing]

theorem Field.commute_present {x y : Field} {m : Memory} (ok : x.view.region.valid m.regions → x.compatible y) :
    x.apply (y.apply m) = y.apply (x.apply m) := by
  by_cases h : x.view.region.valid m.regions
  · exact Field.commute (ok h) m
  · rw [x.missing h,x.missing (by simpa [Field.apply,RepeatedStores.writeField,ByteRegion.modify] using h)]

end ViveProofs.Concurrency.Confluence
