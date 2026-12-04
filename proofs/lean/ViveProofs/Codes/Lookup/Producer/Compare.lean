-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Image

/-! A successful probe compares the length and then the complete
    stored word sequence in exactly the producer's sort order. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)

theorem next_word (i : Nat) : i.toUInt64+1 = (i+1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add]
  change (i % 2^64 + 1) % 2^64 = (i+1) % 2^64
  omega

def Stored (data : Array UInt64) (pos : Nat) (ys : List UInt64) :=
  ∀ (i : Nat) w, ys[i]? = some w → data[pos+i]? = some w

theorem Stored.tail (s : Stored data pos (y::ys)) : Stored data (pos+1) ys := by
  intro i w found
  have take := s (i+1) w found
  rw [show pos+1+i = pos+(i+1) by omega]; exact take

theorem compare_eq (h : Stored data pos ys) (len : xs.length = ys.length) (fits : pos+xs.length < 2^64) :
    compareWords data pos.toUInt64 xs = some (compare xs ys) := by
  induction xs generalizing pos ys with
  | nil => cases ys <;> simp_all [compareWords]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have bound : pos < 2^64 := by omega
      have at_ : data[pos.toUInt64.toNat]? = some y := by
        change data[pos%2^64]? = some y
        rw [Nat.mod_eq_of_lt bound]
        exact h 0 _ rfl
      rw [compareWords,at_,List.compare_cons_cons]
      simp only [bind,Option.bind]
      change (if x < y then some .lt else if y < x then some .gt else compareWords data (pos.toUInt64+1) xs)
        = some ((compareOfLessAndEq x y).then (compare xs ys))
      unfold compareOfLessAndEq
      by_cases lt : x < y
      · simp [lt]
      by_cases eq : x = y
      · subst y
        rw [next_word, ih h.tail (by simpa using len) (by simp only [List.length_cons] at fits; omega)]
        simp [lt]
      · have gt : y < x := by
          change ¬ x.toNat < y.toNat at lt
          have ne : x.toNat ≠ y.toNat := fun both => eq (UInt64.toNat_inj.mp both)
          change y.toNat < x.toNat
          omega
        simp [lt,gt,eq]

def key (xs : List UInt8) := (xs.length,pieces xs)

theorem entry_key (it : Item) : (Packing.entry it).key = key it.1.toList := by
  unfold Entry.key key
  rw [words]
  rfl

theorem probe_eq (fit : Fits bs) (ok : Shaped bs.flatten) (h : bs.flatten[i]? = some e) :
    probe (view m bs) xs i = some (compare (key xs) e.key) := by
  rw [probe,region_at fit ok h]
  simp only [bind,Option.bind]
  change (if xs.length < e.size then some .lt else if e.size < xs.length then some .gt else
    compareWords (view m bs).names (initial bs.flatten i).toUInt64 (pieces xs))
    = some ((compareOfLessAndEq xs.length e.size).then (compare (pieces xs) e.words))
  unfold compareOfLessAndEq
  by_cases lt : xs.length < e.size
  · simp [lt]
  by_cases eq : xs.length = e.size
  · have same : (pieces xs).length = e.words.length := by
      rw [pieces_length,eq,ok _ (List.mem_iff_getElem?.mpr ⟨i,h⟩)]
    have safe : initial bs.flatten i + (pieces xs).length < 2^64 := by
      rw [same,initial]
      have := fit.words
      have := inside Entry.words h
      omega
    have take : Stored (view m bs).names (initial bs.flatten i) e.words := fun _ _ => part h
    simp [eq,compare_eq take same safe]
  · have gt : e.size < xs.length := by omega
    simp [lt,gt,eq]

end ViveProofs.Codes.Lookup.Producer
