-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Image
import ViveProofs.Codes.Membership
import ViveProofs.Text.UTF8

namespace ViveProofs.Codes.Lookup

open Vive.Surface.Frame (CodeGroup)

def bytes (name : String) := name.toUTF8.data.toList

theorem bytes_inj {x y : String} (same : bytes x = bytes y) : x = y := by
  have array : x.toUTF8.data = y.toUTF8.data := Array.toList_inj.mp same
  have full : x.toUTF8 = y.toUTF8 := congrArg ByteArray.mk array
  simpa using congrArg String.fromUTF8? full

/-- Select the lookup key of a member by name and tag. -/
abbrev Keys := String → Nat → Option (List UInt8)

/-- A finite check on the declared keys suffices for all possible byte
    inputs, because the physical slots and the distinct tags have equal
    cardinality and a probe can match just one byte string. -/
def Valid (table : Image) (g : CodeGroup) (keys : Keys) : Prop :=
  table.tags.size = g.members.size ∧ ∀ entry ∈ g.members.toList,
    ((keys entry.1 entry.2).bind (query table)).map UInt64.toNat = some entry.2

instance (table : Image) (g : CodeGroup) (keys : Keys) : Decidable (Valid table g keys) := by
  unfold Valid
  infer_instance

private def tags (t : Image) := t.tags.toList.map UInt64.toNat

private theorem known (valid : Valid t g keys) (mem : (name,i) ∈ g.members.toList) :
    ∃ input v, keys name i = some input ∧ query t input = some v ∧ v.toNat = i := by
  have hit := valid.2 _ mem
  cases key : keys name i with
  | none => simp [key] at hit
  | some input =>
    cases got : query t input with
    | none => simp [key,got] at hit
    | some v => exact ⟨input,v,rfl,got,by simpa [key,got] using hit⟩

private theorem stored {j : Nat} {v : UInt64} (read : t.tags[j]? = some v) : (tags t)[j]? = some v.toNat := by
  simp [tags,read]

private theorem permutation (group : Group g raw) (valid : Valid t g keys) :
    (g.members.toList.map Prod.snd).Perm (tags t) := by
  refine perm_of_subset group.index.legal.values ?_ (by simpa [tags] using valid.1.symm)
  intro i member
  obtain ⟨⟨name,tag⟩,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,v,_,ok,rfl⟩ := known valid mem
  obtain ⟨j,hit,_⟩ := queried ok
  exact List.mem_of_getElem? (stored hit)

private theorem belongs (group : Group g raw) (h : Has raw name i) : (name,i) ∈ g.members.toList := by
  obtain ⟨_,numbered,mem⟩ := h
  rw [group.numbered.unique numbered]
  exact mem

theorem Valid.available (valid : Valid t g keys) (group : Group g raw) (h : Has raw name i) :
    ∃ input, keys name i = some input ∧ input ≠ [] := by
  obtain ⟨input,_,key,hit,_⟩ := known valid (belongs group h)
  exact ⟨input,key,by rintro rfl; change none = some _ at hit; contradiction⟩

private theorem unique_tag {xs : List (String × Nat)} (unique : (xs.map Prod.snd).Nodup)
    (l : (a,i) ∈ xs) (r : (b,i) ∈ xs) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    cases List.mem_cons.mp l with
    | inl eq =>
      subst x
      cases List.mem_cons.mp r with
      | inl eq => exact (Prod.mk.inj eq).1.symm
      | inr mem => exact (fresh (List.mem_map.mpr ⟨_,mem,rfl⟩)).elim
    | inr left =>
      cases List.mem_cons.mp r with
      | inl eq =>
        subst x
        exact (fresh (List.mem_map.mpr ⟨_,left,rfl⟩)).elim
      | inr right => exact ih tail left right

theorem Valid.unique (valid : Valid t g keys) (group : Group g raw)
    (l : Has raw a i) (r : Has raw b j) (same : keys a i = keys b j) : a = b ∧ i = j := by
  have x := belongs group l
  have y := belongs group r
  have first := valid.2 _ x
  have second := valid.2 _ y
  rw [same] at first
  have id : i = j := Option.some.inj (first.symm.trans second)
  subst j
  exact ⟨unique_tag group.index.legal.values x y,rfl⟩

/-- A successful search of the four checked tables identifies exactly
    the key and tag of a member of the originating family. -/
theorem query_iff (group : Group g raw) (valid : Valid t g keys) (input : List UInt8) (v : UInt64) :
    query t input = some v ↔ ∃ name, keys name v.toNat = some input ∧ Has raw name v.toNat := by
  constructor
  · intro hit
    obtain ⟨j,entry,matched⟩ := queried hit
    have slots := permutation group valid
    have distinct := slots.nodup_iff.mp group.index.legal.values
    obtain ⟨⟨name,id⟩,member,tagEq⟩ :=
      List.mem_map.mp (slots.mem_iff.mpr (List.mem_of_getElem? (stored entry)))
    change id = v.toNat at tagEq
    subst id
    obtain ⟨key,candidate,k,known_,same⟩ := known valid member
    cases UInt64.toNat_inj.mp same
    obtain ⟨p,entry',matched'⟩ := queried known_
    have sameIndex := List.getElem?_inj (List.getElem?_eq_some_iff.mp (stored entry)).1 distinct
      ((stored entry).trans (stored entry').symm)
    subst p
    rw [probe_unique matched' matched] at k
    exact ⟨name,k,_,group.numbered,member⟩
  · rintro ⟨name,k,mem⟩
    obtain ⟨key,candidate,match_,hit,same⟩ := known valid (belongs group mem)
    rw [Option.some.inj (match_.symm.trans k)] at hit
    rw [hit,UInt64.toNat_inj.mp same]

theorem miss_iff (group : Group g raw) (valid : Valid t g keys) (input : List UInt8) :
    query t input = none ↔ ∀ name i, Has raw name i → keys name i ≠ some input := by
  constructor
  · rintro miss name i mem eq
    obtain ⟨key,_,k,ok,_⟩ := known valid (belongs group mem)
    rw [Option.some.inj (k.symm.trans eq),miss] at ok
    contradiction
  · intro absent
    cases q : query t input with
    | none => rfl
    | some v =>
      obtain ⟨name,eq,hit⟩ := (query_iff group valid ..).mp q
      exact (absent name _ hit eq).elim

end ViveProofs.Codes.Lookup
