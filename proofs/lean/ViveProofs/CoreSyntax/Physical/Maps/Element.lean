-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Words

/-! Reading one entry from a layout set keeps its named tag and
    concrete layout, with a fresh tag in the accumulated list. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (ByteLayout LayoutSet)
open Header (identifier_iff bind_iff)

theorem add_iff : LayoutSet.add prev token = .ok result ↔
    ∃ item, Element token item ∧ item.1 ∉ prev.map Prod.fst ∧ result = item::prev := by
  constructor
  · intro read
    unfold LayoutSet.add at read
    split at read
    · rename_i tag layout parts
      obtain ⟨key,hit,rest⟩ := bind_iff.mp read
      have id := identifier_iff.mp hit
      rw [id.2] at rest
      cases e : prev.lookup tag with
      | some _ => simp [e,bind,Except.bind] at rest
      | none =>
        cases found : ByteLayout.parse layout with
        | error _ => simp [e,found,bind,Except.bind,pure,Except.pure] at rest
        | ok l =>
          simp [e,found,bind,Except.bind,pure,Except.pure] at rest
          rw [Physical.Bytes.layout_iff.mp found] at parts
          exact ⟨(tag,l),⟨(colon_iff.mp parts).1,id.1⟩,(absent _).mp e,rest.symm⟩
    · cases read
  · rintro ⟨⟨tag,l⟩,⟨rfl,n⟩,fresh,rfl⟩
    have split_ := divided n (spelling l)
    have member := identifier_iff.mpr ⟨n,rfl⟩
    have key := (absent _).mpr fresh
    have layout := Physical.Bytes.layout_iff.mpr (rfl : l.spelling = l.spelling)
    simp [LayoutSet.add,split_,member,key,layout,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Physical.Maps
