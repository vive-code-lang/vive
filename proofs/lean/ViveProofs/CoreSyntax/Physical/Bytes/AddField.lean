-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Field
import ViveProofs.CoreSyntax.Physical.Bytes.Bounds

/-! One field declaration has a valid name, layout and word offset.
    Check its extent, name and interval against all earlier entries. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteField ByteFields ByteLayout)
open Header (identifier_iff bind_iff)

def Added (extent : UInt64) (prior : List ByteField) (text : String) (f : ByteField) :=
  Entry text f ∧ Fits extent f ∧ ∀ g ∈ prior, Separate g f

theorem Added.read (h : Added size prev text f) : ByteFields.addField name size prev text = .ok (f::prev) := by
  obtain ⟨entry,fits,disjoint⟩ := h
  obtain ⟨num,⟨body,first,second⟩,numOk⟩ := entry.parts
  have id := identifier_iff.mpr ⟨entry.1,rfl⟩
  obtain ⟨v,e,bound⟩ := (ByteLayout.literalEnd?_fits f.layout f.offset size).mpr fits.2
  have ends := end_value.mp e
  obtain ⟨fresh,no⟩ := (prior_iff ends).mpr disjoint
  have value := literal_iff.mpr numOk
  unfold conflict at no
  simp [ByteFields.addField,first,second,id,fits.1,fresh,value,layout_roundtrip,e,
    Option.filter_some,bound,no,bind,Except.bind,pure,Except.pure]

theorem added (h : ByteFields.addField name size prev text = .ok out) :
    ∃ f, Added size prev text f ∧ out = f::prev := by
  unfold ByteFields.addField at h
  split at h
  case h_2 => contradiction
  rename_i key body first
  split at h
  case h_2 => contradiction
  rename_i code lit second
  rw [bind_iff] at h
  obtain ⟨k,id,h⟩ := h
  obtain ⟨valid,rfl⟩ := identifier_iff.mp id
  by_cases reserved : k = "extent"
  · simp [reserved,bind,Except.bind,throw] at h
  by_cases fresh : prev.any (·.name == k)
  · simp [reserved,fresh,bind,Except.bind,throw] at h; contradiction
  simp [reserved,fresh,bind_iff] at h
  obtain ⟨offset,read,layout,parse,h⟩ := h
  have num := literal_iff.mp read
  have eq := layout_iff.mp parse
  subst code
  let f : ByteField := ⟨k,offset,layout⟩
  have spelling : Entry text f :=
    ⟨valid,lit,num,(spelling_iff valid num).mp ⟨body,first,second⟩⟩
  split at h <;> try contradiction
  rename_i last readEnd
  obtain ⟨end_,bound⟩ := (limit_iff (f := f)).mp readEnd
  cases hit : prev.find? (conflict · offset last) with
  | some g =>
    unfold conflict at hit
    rw [hit] at h
    contradiction
  | none =>
    have safe := (prior_iff end_).mp ⟨Bool.eq_false_iff.mpr fresh,hit⟩
    unfold conflict at hit
    rw [hit] at h
    exact ⟨f,⟨spelling,⟨reserved,bound⟩,safe⟩,(Except.ok.inj h).symm⟩

theorem added_iff : ByteFields.addField name size prev text = .ok out ↔
    ∃ f, Added size prev text f ∧ out = f::prev :=
  ⟨added,fun ⟨_,h,eq⟩ => eq ▸ h.read⟩

end ViveProofs.CoreSyntax.Physical.Bytes
