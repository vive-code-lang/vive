-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Query

/-! The reference arithmetic bounds can be stated either on the
    original keys or on the three sizes of the emitted word arrays. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)

def length_ (it : Item) := ceiling it.1.size

def wordsNeeded (xs : Array Item) := (xs.toList.map length_).sum

private theorem sum_eq {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h <;> simp_all [List.sum_cons,Nat.add_left_comm]

theorem count_words (xs : Array Item) : (generated xs).names.size = wordsNeeded xs := by
  have p := (permutation xs).map (fun e => e.words.length)
  simp only [generated_eq,view,image,Packing.collect,List.size_toArray,List.length_flatMap]
  rw [sum_eq p,List.map_map]
  simp [wordsNeeded,length_,ceiling,Function.comp_def,Packing.entry]
  rfl

theorem count_buckets (xs : Array Item) : (generated xs).buckets.size = Packing.count xs.size+1 := by
  simp [generated_eq,view,image,Packing.collect,positions_size,size]

structure Capacity (xs : Array Item) : Prop where
  buckets : Packing.count xs.size < 2^64
  rows : xs.size < 2^64
  words : 8*wordsNeeded xs+7 < 2^64

theorem Capacity.fit (c : Capacity xs) : Fits (groups xs) := by
  refine ⟨by rw [size]; exact c.buckets,by simpa [(permutation xs).length_eq] using c.rows,?_⟩
  have eq : ((groups xs).flatten.flatMap Entry.words).length = wordsNeeded xs := count_words xs
  exact eq ▸ c.words

theorem capacity_of_tables (a : (generated xs).buckets.size ≤ 65536) (b : (generated xs).tags.size ≤ 65536)
    (c : (generated xs).names.size ≤ 65536) : Capacity xs := by
  rw [count_buckets] at a
  rw [count_tags] at b
  rw [count_words] at c
  exact ⟨by omega,by omega,by omega⟩

theorem consistent_of_nodup (h : (xs.toList.map Prod.fst).Nodup) : Consistent xs := by
  intro a aa b bb same
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp aa
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp bb
  have eq : (xs.toList.map Prod.fst)[i]? = (xs.toList.map Prod.fst)[j]? := by
    simp only [List.getElem?_map,hit,found,Option.map,same]
  have fit := (List.getElem?_eq_some_iff.mp hit).1
  have ij : i=j := List.getElem?_inj (by simpa using fit) h eq
  subst j
  rw [Option.some.inj (hit.symm.trans found)]

structure Admissible (xs : Array Item) : Prop where
  unique : (xs.toList.map Prod.fst).Nodup
  bounds : ∀ it ∈ xs.toList, it.1 ≠ #[] ∧ it.2 < 2^64

theorem Admissible.hit (h : Admissible xs) (c : Capacity xs) (mem : it ∈ xs.toList) :
    (query (generated xs) it.1.toList).map UInt64.toNat = some it.2 := by
  obtain ⟨nonempty,tag⟩ := h.bounds it mem
  have positive : 0 < it.1.size := by apply Nat.pos_of_ne_zero; simpa using nonempty
  rw [query_hit c.fit (consistent_of_nodup h.unique) mem positive]
  change some (it.2%2^64) = _
  rw [Nat.mod_eq_of_lt tag]

theorem Admissible.hit_iff {tag : UInt64} (h : Admissible xs) (c : Capacity xs) :
    query (generated xs) input = some tag ↔ (input.toArray,tag.toNat) ∈ xs.toList := by
  constructor
  · intro hit
    obtain ⟨n,mem,rfl⟩ := query_member c.fit hit
    have bound := (h.bounds _ mem).2
    change (input.toArray,n%2^64) ∈ _
    rw [Nat.mod_eq_of_lt bound]
    exact mem
  · intro mem
    have nonempty := (h.bounds _ mem).1
    have positive : 0 < input.toArray.size := by rw [List.size_toArray,List.length_pos_iff]; simpa using nonempty
    simpa using query_hit c.fit (consistent_of_nodup h.unique) mem positive

instance : Decidable (Capacity xs) := decidable_of_iff
  (Vive.Surface.Frame.CodeLookup.Packing.count xs.size < 2^64 ∧ xs.size < 2^64 ∧ 8*wordsNeeded xs + 7 < 2^64)
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.buckets,h.rows,h.words⟩⟩

instance : Decidable (Admissible xs) := decidable_of_iff
  ((xs.toList.map Prod.fst).Nodup ∧ ∀ it ∈ xs.toList, it.1 ≠ #[] ∧ it.2 < 2^64)
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.unique,h.bounds⟩⟩

end ViveProofs.Codes.Lookup.Producer
