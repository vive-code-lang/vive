-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Image
import ViveProofs.Codes.Membership

namespace ViveProofs.Codes.Lookup

open Vive.Surface.Frame (CodeGroup)

def bytes (name : String) := name.toUTF8.data.toList

/-- A finite check on the declared names suffices for all possible byte
    inputs, because the physical slots and the distinct tags have equal
    cardinality and a probe can match just one spelling. -/
def Valid (table : Image) (g : CodeGroup) : Prop :=
  table.tags.size = g.members.size ∧ ∀ entry ∈ g.members.toList,
    (query table (bytes entry.1)).map UInt64.toNat = some entry.2

instance (table : Image) (g : CodeGroup) : Decidable (Valid table g) := by unfold Valid; infer_instance

private def tags (t : Image) := t.tags.toList.map UInt64.toNat

private theorem known (valid : Valid t g) (mem : (name,i) ∈ g.members.toList) :
    ∃ v, query t (bytes name) = some v ∧ v.toNat = i := by
  have hit := valid.2 _ mem
  cases run : query t (bytes name) with
  | none => simp [run] at hit
  | some v => exact ⟨v,rfl,by simpa [run] using hit⟩

private theorem stored {j : Nat} {v : UInt64} (read : t.tags[j]? = some v) : (tags t)[j]? = some v.toNat := by
  simp [tags,read]

private theorem permutation (group : Group g raw) (valid : Valid t g) :
    (g.members.toList.map Prod.snd).Perm (tags t) := by
  refine perm_of_subset group.index.legal.values ?_ (by simpa [tags] using valid.1.symm)
  intro i member
  obtain ⟨⟨name,tag⟩,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨v,ok,rfl⟩ := known valid mem
  obtain ⟨j,hit,_⟩ := queried ok
  exact List.mem_of_getElem? (stored hit)

/-- A successful search of the four checked tables is exactly a name and
    tag of the originating family. The proof covers empty, partial, foreign
    and non-text byte inputs as well as every stored name. -/
theorem query_iff (group : Group g raw) (valid : Valid t g) (input : List UInt8) (v : UInt64) :
    query t input = some v ↔ ∃ name, bytes name = input ∧ Has raw name v.toNat := by
  constructor
  · intro hit
    obtain ⟨j,entry,matched⟩ := queried hit
    have slots := permutation group valid
    have distinct := slots.nodup_iff.mp group.index.legal.values
    obtain ⟨⟨name,tag⟩,member,tagEq⟩ :=
      List.mem_map.mp (slots.mem_iff.mpr (List.mem_of_getElem? (stored entry)))
    change tag = v.toNat at tagEq
    subst tag
    obtain ⟨candidate,known_,same⟩ := known valid member
    cases UInt64.toNat_inj.mp same
    obtain ⟨k,entry',matched'⟩ := queried known_
    have sameIndex := List.getElem?_inj (List.getElem?_eq_some_iff.mp (stored entry)).1 distinct
      ((stored entry).trans (stored entry').symm)
    subst k
    exact ⟨name,probe_unique matched' matched,_,group.numbered,member⟩
  · rintro ⟨name,rfl,_,numbered,mem⟩
    have source := group.numbered.unique numbered
    rw [←source] at mem
    obtain ⟨candidate,hit,same⟩ := known valid mem
    rw [hit,UInt64.toNat_inj.mp same]

theorem miss_iff (group : Group g raw) (valid : Valid t g) (input : List UInt8) :
    query t input = none ↔ ∀ name i, Has raw name i → bytes name ≠ input := by
  constructor
  · rintro miss name i ⟨_,numbered,entry⟩ rfl
    rw [←group.numbered.unique numbered] at entry
    obtain ⟨_,ok,_⟩ := known valid entry
    rw [miss] at ok
    contradiction
  · intro absent
    cases q : query t input with
    | none => rfl
    | some v =>
      obtain ⟨name,eq,hit⟩ := (query_iff group valid ..).mp q
      exact (absent name _ hit eq).elim

end ViveProofs.Codes.Lookup
