-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Alignment

/-! Read the numeric tables as the word arrays of the reference
    search. The bounds prevent wrap at a bucket boundary or at
    the next aligned word. They follow from the source table limits. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)

def image (mask : Nat) (t : Packing.Image) : Image := {
  longest := t.longest.toUInt64
  mask := mask.toUInt64
  names := t.words
  offsets := t.offsets.map Nat.toUInt64
  tags := t.tags.map Nat.toUInt64
  buckets := t.boundaries.map Nat.toUInt64 }

def view (mask : Nat) (bs : List (List Entry)) := image mask (Packing.collect bs)

def generated (xs : Array Item) := image (mask xs) (Packing.generate xs)

theorem generated_eq (xs : Array Item) : generated xs = view (mask xs) (groups xs) := rfl

structure Fits (bs : List (List Entry)) : Prop where
  count : bs.length < 2^64
  tags : bs.flatten.length < 2^64
  words : 8*(bs.flatten.flatMap Entry.words).length+7 < 2^64

theorem Fits.item (s : Fits bs) (valid : Shaped bs.flatten) (h : e ∈ bs.flatten) : e.size < 2^64 := by
  have total := s.words
  have len := valid _ h
  unfold WellSized at len
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp h
  have le := inside Entry.words hit
  omega

theorem collect_words (bs : List (List Entry)) :
    (Packing.collect bs).words = (bs.flatten.flatMap Entry.words).toArray := by
  simp only [Packing.collect]
  rw [←List.foldl_map (f := Entry.words),←List.foldl_flatten]
  simp [List.flatMap]

theorem tag {i : Nat} (h : (bs : List (List Entry)).flatten[i]? = some e) :
    (view m bs).tags[i]? = some e.tag.toUInt64 := by simp [view,image,Packing.collect,h,-List.map_flatten]

theorem offset (fit : i ≤ (bs : List (List Entry)).flatten.length) :
    (view m bs).offsets[i]? = some (stop bs.flatten i).toUInt64 := by
  simp [view,image,Packing.collect,position_at _ _ fit,stop]

theorem boundary (fit : i ≤ (bs : List (List Entry)).length) :
    (view m bs).buckets[i]? = some (base bs i).toUInt64 := by
  simp [view,image,boundary_at _ fit]

theorem part (h : (bs : List (List Entry)).flatten[i]? = some e) (found : e.words[j]? = some w) :
    (view m bs).names[initial bs.flatten i+j]? = some w := by
  simpa [view,image,collect_words,initial] using at_member Entry.words h found

theorem region_at (fit : Fits bs) (ok : Shaped bs.flatten) (h : bs.flatten[i]? = some e) :
    region (view m bs) i = some ((initial bs.flatten i).toUInt64,e.size) := by
  have live := (List.getElem?_eq_some_iff.mp h).1
  have hi := fit.words
  have left := end_le ok i
  have right := end_le ok (i+1)
  have cut := rounded ok i
  have loc := end_at ok h
  have read := difference (n:=stop bs.flatten i) (stop_:=stop bs.flatten (i+1)) (size_:=e.size) (by omega) (by omega) (by rw [cut,loc])
  rw [region,offset (by omega),offset (by omega)]
  change some (align (stop bs.flatten i) >>> 3, ((stop bs.flatten (i+1)).toUInt64 - align (stop bs.flatten i)).toNat) = _
  rw [read,align_word (by omega),cut]

end ViveProofs.Codes.Lookup.Producer
