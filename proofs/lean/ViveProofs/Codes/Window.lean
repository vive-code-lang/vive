-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Spelling.Packed
import ViveProofs.Codes.Lookup.Producer.Span

/-! Spelling and byte-column pools share cumulative decoded endpoints. -/
namespace ViveProofs.Codes
open Vive.Surface.Frame
open Lookup.Producer (start)

/-- Mathematical little-endian value at the given word index. -/
def packedWord (words : Array UInt8) (width i : Nat) :=
  ((words.toList.drop (i*width)).take width).foldr (fun b n => b.toNat + 256*n) 0

/-- Two endpoint loads select exactly one byte string, possibly empty. -/
def ByteWindow (pool : BytePool) (i : Nat) (expected : List UInt8) :=
  ∃ offsets payload, Vive.Core.ByteLiterals.decode pool.offsets = .ok offsets ∧
    Vive.Core.ByteLiterals.decode pool.payload = .ok payload ∧
    let lo := packedWord offsets pool.layout.bytes i
    let hi := packedWord offsets pool.layout.bytes (i+1)
    !pool.layout.bigEndian ∧ (i+2)*pool.layout.bytes ≤ offsets.size ∧
      lo ≤ hi ∧ hi ≤ payload.size ∧ (payload.toList.drop lo).take (hi-lo) = expected

namespace ByteWindow

def collect (width : String → Nat) (parts : List String) :=
  parts.foldl (BytePool.append width) ("",#[0])

structure Offsets (width : String → Nat) (parts : List String) (pool : String × Array Nat) : Prop where
  text : pool.1 = String.join parts
  count : pool.2.size = parts.length+1
  top : pool.2.back! = width pool.1
  entry : ∀ j ≤ parts.length, pool.2[j]? = some (width (String.join (parts.take j)))

theorem offsets (empty : width "" = 0) (parts) : Offsets width parts (collect width parts) := by
  have scan (xs : List String) : Offsets width xs.reverse (collect width xs.reverse) := by
    induction xs with
    | nil =>
      refine ⟨rfl,rfl,empty.symm,?_⟩
      intro j live
      simp only [List.reverse_nil,List.length_nil,Nat.le_zero_eq] at live
      subst j; simp [collect,empty,String.join]
    | cons x tail ih =>
      let before := tail.reverse
      let buf := collect width before
      rw [List.reverse_cons]
      change Offsets width (before ++ [x]) (collect width (before ++ [x]))
      change Offsets width before buf at ih
      have appended : collect width (before ++ [x]) = BytePool.append width buf x := by
        simp [collect,buf,List.foldl_append]
      have written : buf.1 ++ x = String.join (before ++ [x]) := by simp [ih.text,String.join,List.foldl_append]
      rw [appended,BytePool.append]
      refine ⟨written,by simpa using ih.count,by simp,?_⟩
      intro j live
      rw [Array.getElem?_push,ih.count]
      by_cases last : j = before.length+1
      · have full : j = (before ++ [x]).length := by simpa using last
        rw [if_pos last,full,List.take_length,written]
      · have old : j ≤ before.length := by simp at live; omega
        rw [if_neg last,List.take_append_of_le_length old,ih.entry _ old]
  simpa using scan parts.reverse

/-- A decoded length for each prefix suffices for both literal loads,
    regardless of how the cells encode their bytes. -/
theorem of_offsets {rows : List α} {text : α → String} {bytes : α → List UInt8}
    (h : Offsets width (rows.map text) buf)
    (len : ∀ xs : List α, width (String.join (xs.map text)) = (xs.flatMap bytes).length)
    (decoded : Vive.Core.ByteLiterals.decode literal = .ok (rows.flatMap bytes).toArray)
    (fits : width buf.1 < 2^64) (fmt : Vive.Core.ByteLayout)
    (load : !fmt.bigEndian ∧ width buf.1 < 2^(8*fmt.bytes)) (hit : rows[i]? = some item) :
    ByteWindow ⟨rows.length,fmt,BytePool.words buf.2 fmt.bytes,literal⟩ i (bytes item) := by
  obtain ⟨data,encoded⟩ : ∃ data, Vive.Core.ByteLiterals.decode (BytePool.words buf.2 fmt.bytes) = .ok data :=
    ⟨_,packed_literal ..⟩
  have size : width buf.1 = (rows.flatMap bytes).length := by rw [h.text,len]
  have read (j) (bound : j ≤ rows.length) : packedWord data fmt.bytes j = start bytes rows j := by
    have entry := h.entry j (by simpa using bound)
    rw [←List.map_take,len] at entry
    have limit := Lookup.Producer.start_le bytes rows j
    rw [←size] at limit
    exact (packed_at entry (Nat.lt_of_le_of_lt limit fits) (Nat.lt_of_le_of_lt limit load.2) encoded).2
  refine ⟨_,_,encoded,decoded,?_⟩
  have live := (List.getElem?_eq_some_iff.mp hit).1
  dsimp only
  rw [read i (by omega),read (i+1) (by omega),Lookup.Producer.next_start bytes hit]
  refine ⟨load.1,?_,by omega,?_,?_⟩
  · rw [packed_length encoded,h.count,List.length_map]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [List.size_toArray]
    exact Lookup.Producer.inside bytes hit
  · rw [Lookup.Producer.span bytes hit,Nat.add_sub_cancel_left,List.take_left]

end ByteWindow
end ViveProofs.Codes
