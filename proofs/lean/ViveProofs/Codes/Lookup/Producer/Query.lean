-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Bounds
import ViveProofs.Codes.Lookup.Producer.Bisect

/-! Queries on the producer's numeric image recover exactly the
    tag attached to the requested nonempty source byte sequence. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)

def Consistent (xs : Array Item) :=
  ∀ a ∈ xs.toList, ∀ b ∈ xs.toList, a.1 = b.1 → a.2 = b.2

theorem indexed (fit : Fits (groups xs)) (live : i < Packing.count xs.size) :
    Indexed (generated xs) bytes (base (groups xs) i) (sorted xs i) := by
  refine ⟨?_,sorted_order⟩
  intro j e hit
  have cell : (groups xs).flatten[base (groups xs) i+j]? = some e := by
    simpa [base,List.flatMap] using at_member id (at_group xs i live) hit
  exact ⟨probe_eq fit (shaped xs) cell,tag cell⟩

theorem query_hit (fit : Fits (groups xs)) (ok : Consistent xs)
    (mem : it ∈ xs.toList) (live : 0 < it.1.size) :
    query (generated xs) it.1.toList = some it.2.toUInt64 := by
  let i := Packing.index (mask xs) it.1
  have valid : i < Packing.count xs.size := index_lt _ _
  have place := at_group xs i valid
  have hit : Packing.entry it ∈ (groups xs).flatten := (present xs).mpr ⟨it,mem,rfl⟩
  have read : bucket (generated xs) it.1.toList = some (base (groups xs) i,base (groups xs) (i+1)) :=
    bucket_eq fit (shaped xs) hit live rfl (by change i < (groups xs).length; rwa [size])
  have stop_ : base (groups xs) (i+1) = base (groups xs) i + (sorted xs i).length := next_start id place
  have same : ∀ y ∈ sorted xs i, y.key = key it.1.toList → y.tag = it.2 := by
    intro y found eq
    obtain ⟨other,member,_,rfl⟩ := selected_iff.mp found
    exact ok other member it mem ((key_iff _ _).mp (eq.trans (entry_key it).symm))
  rw [query,read,stop_]
  exact (indexed fit valid).search same (stored xs it mem) (entry_key it)

theorem count_tags (xs : Array Item) : (generated xs).tags.size = xs.size := by
  simp [generated_eq,view,image,Packing.collect,-List.map_flatten,(permutation xs).length_eq]

theorem query_member (fit : Fits (groups xs)) (h : query (generated xs) input = some v) :
    ∃ tag, (input.toArray,tag) ∈ xs.toList ∧ tag.toUInt64 = v := by
  obtain ⟨i,hit,eq⟩ := queried h
  have live := (Array.getElem?_eq_some_iff.mp hit).1
  rw [count_tags] at live
  have bound : i < (groups xs).flatten.length := by simpa [(permutation xs).length_eq]
  have at_ := List.getElem?_eq_getElem bound
  obtain ⟨it,mem,same⟩ := (present xs).mp (List.getElem_mem bound)
  rw [←same] at at_
  have number : it.2.toUInt64 = v := Option.some.inj ((tag at_).symm.trans hit)
  have right : probe (generated xs) it.1.toList i = some .eq := by
    rw [generated_eq,probe_eq fit (shaped xs) at_,entry_key,Std.ReflOrd.compare_self]
  have input_ := probe_unique eq right
  subst input
  exact ⟨it.2,by rw [Array.toArray_toList]; exact mem,number⟩

theorem query_empty (t : Image) : query t [] = none := rfl

theorem query_iff (fit : Fits (groups xs)) (ok : Consistent xs) :
    query (generated xs) input = some v ↔
      input ≠ [] ∧ ∃ tag, (input.toArray,tag) ∈ xs.toList ∧ tag.toUInt64 = v := by
  constructor
  · intro h
    refine ⟨?_,query_member fit h⟩
    rintro rfl
    rw [query_empty] at h
    contradiction
  · rintro ⟨live,tag,mem,rfl⟩
    have nonempty : 0 < input.toArray.size := by simpa using List.length_pos_iff.mpr live
    simpa using query_hit fit ok mem nonempty

end ViveProofs.Codes.Lookup.Producer
