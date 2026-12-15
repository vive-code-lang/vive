-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Capacity
import ViveProofs.CoreSyntax.Physical.Tables.Width

/-! Each column of the producer image has an independent element
    count and width. These bounds justify every emitted numeral. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
namespace Render

inductive Field where
  | names | offsets | tags | buckets
  deriving DecidableEq

def fields := [Field.names,.offsets,.tags,.buckets]

def Field.suffix : Field → String
  | .names => "names" | .offsets => "offsets" | .tags => "tags" | .buckets => "buckets"

def Field.read (t : Image) : Field → Array UInt64
  | .names => t.names | .offsets => t.offsets | .tags => t.tags | .buckets => t.buckets

def Field.values (t : Packing.Image) : Field → List Nat
  | .names => t.words.toList.map UInt64.toNat
  | .offsets => t.offsets.toList | .tags => t.tags.toList | .buckets => t.boundaries.toList

def Field.bound (t : Packing.Image) : Field → Nat
  | .names => 2^(8 * min 8 t.longest) - 1
  | .offsets => 8*t.words.size | .tags => t.largest | .buckets => t.tags.size

theorem Field.read_eq (f : Field) : (f.read (image m t)).toList = (f.values t).map Nat.toUInt64 := by
  cases f <;> simp [read,image,values,Function.comp_def]

theorem count_offsets (xs : Array Item) : (generated xs).offsets.size = xs.size+1 := by
  simp [generated_eq,view,image,Packing.collect,positions_size,(permutation xs).length_eq]

/-- Exactly the producer's upper bounds on table lengths. -/
structure Limits (xs : Array Item) : Prop where
  payload : wordsNeeded xs ≤ Vive.Core.TableSpec.maxCount
  offsets : xs.size+1 ≤ Vive.Core.TableSpec.maxCount
  buckets : Packing.count xs.size+1 ≤ Vive.Core.TableSpec.maxCount

instance : Decidable (Limits xs) := decidable_of_iff
  (wordsNeeded xs ≤ Vive.Core.TableSpec.maxCount ∧ xs.size+1 ≤ Vive.Core.TableSpec.maxCount ∧
    Packing.count xs.size+1 ≤ Vive.Core.TableSpec.maxCount)
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.payload,h.offsets,h.buckets⟩⟩

theorem Limits.capacity (h : Limits xs) : Capacity xs := by
  apply capacity_of_tables
  · rw [count_buckets]; exact h.buckets
  · rw [count_tags]; exact Nat.le_trans (by omega) h.offsets
  · rw [count_words]; exact h.payload

theorem Limits.iff_sizes : Limits xs ↔ ∀ f : Field, (f.read (generated xs)).size ≤ Vive.Core.TableSpec.maxCount := by
  constructor
  · intro h f
    cases f <;> simp only [Field.read,count_tags,count_words,count_offsets,count_buckets]
    · exact h.payload
    · exact h.offsets
    · exact Nat.le_trans (by omega) h.offsets
    · exact h.buckets
  · intro h
    exact ⟨count_words xs ▸ h .names,count_offsets xs ▸ h .offsets,count_buckets xs ▸ h .buckets⟩

theorem positive (filled : 0 < xs.size) (valid : Admissible xs) (f : Field) :
    0 < (f.read (generated xs)).size := by
  cases f <;> simp only [Field.read,count_tags,count_words,count_offsets,count_buckets]
  · obtain ⟨x,tail,eq⟩ := List.exists_cons_of_ne_nil (l:=xs.toList) (List.length_pos_iff.mp filled)
    have fst := (valid.bounds x (by rw [eq]; simp)).1
    have pos : x.1.size ≠ 0 := by simpa using fst
    simp only [wordsNeeded,eq,List.map_cons,List.sum_cons,length_,ceiling]
    omega
  all_goals omega

private theorem bits (n : Nat) : 256^n = 2^(8*n) := by rw [Nat.pow_mul]

theorem block_bound (xs : Array UInt8) (i : Nat) (len : xs.size ≤ n) :
    (Packing.block xs i).toNat ≤ 2^(8 * min 8 n)-1 := by
  rw [block_eq]
  have l : (block xs.toList i).length ≤ min 8 n := by
    simp only [block,List.length_take,List.length_drop,Array.length_toList]
    omega
  have b := CoreSyntax.Physical.Tables.word_bound (bytes:=block xs.toList i) (by omega)
  have p := Nat.pow_le_pow_right (n:=256) (by decide) l
  rw [bits (min 8 n)] at p
  omega

theorem word_bound (h : w ∈ (Packing.generate xs).words.toList) :
    w.toNat ≤ Field.names.bound (Packing.generate xs) := by
  rw [Packing.generate,collect_words] at h
  change w ∈ ((groups xs).flatten.flatMap Entry.words) at h
  obtain ⟨e,mem,part⟩ := List.mem_flatMap.mp h
  have le := le_maximum Entry.size mem
  obtain ⟨it,_,rfl⟩ := (present xs).mp mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp part
  exact block_bound _ _ le

theorem Field.inside (f : Field) (mem : n ∈ f.values (Packing.generate xs)) :
    n ≤ f.bound (Packing.generate xs) := by
  cases f with
  | names =>
    obtain ⟨w,hit,rfl⟩ := List.mem_map.mp mem
    exact word_bound hit
  | offsets =>
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    change (Packing.positions Packing.byteEnd (groups xs).flatten).toList[i]? = some _ at hit
    have live := (List.getElem?_eq_some_iff.mp hit).1
    simp only [Array.length_toList,positions_size] at live
    rw [Array.getElem?_toList,position_at _ _ (by omega)] at hit
    rw [←Option.some.inj hit]
    simp only [Field.bound,Packing.generate,collect_words,List.size_toArray]
    exact end_le (shaped xs) _
  | tags =>
    change n ∈ (groups xs).flatten.map Entry.tag at mem
    obtain ⟨e,hit,rfl⟩ := List.mem_map.mp mem
    exact le_maximum Entry.tag hit
  | buckets =>
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    change (Packing.collect (groups xs)).boundaries.toList[i]? = some _ at hit
    have live := (List.getElem?_eq_some_iff.mp hit).1
    simp only [Array.length_toList,Packing.collect,positions_size] at live
    rw [Array.getElem?_toList,boundary_at _ (by omega)] at hit
    rw [←Option.some.inj hit]
    have := start_le id (groups xs) i
    change base (groups xs) i ≤ ((groups xs).flatten.map Entry.tag).length
    simpa [base,List.flatMap,-List.map_flatten] using this

theorem Field.fits (f : Field) (valid : Admissible xs) (size_ : Capacity xs) :
    f.bound (Packing.generate xs) < 2^64 := by
  cases f with
  | names =>
    change 2^(8*min 8 (Packing.generate xs).longest)-1 < 2^64
    have le := Nat.pow_le_pow_right (n:=2) (by decide) (show 8*min 8 (Packing.generate xs).longest ≤ 64 by omega)
    omega
  | offsets =>
    change 8*(generated xs).names.size < _
    rw [count_words]
    have := size_.words
    omega
  | tags =>
    change maximum Entry.tag (groups xs).flatten < _
    have le : maximum Entry.tag (groups xs).flatten ≤ 2^64-1 := by
      refine (maximum_le _ _ _ _).mpr ⟨by decide,?_⟩
      intro e mem
      obtain ⟨it,hit,rfl⟩ := (present xs).mp mem
      have := (valid.bounds it hit).2
      change it.2 ≤ _
      omega
    omega
  | buckets =>
    change ((groups xs).flatten.map Entry.tag).length < _
    simpa [(permutation xs).length_eq,-List.map_flatten] using size_.rows

end Render

end ViveProofs.Codes.Lookup.Producer
