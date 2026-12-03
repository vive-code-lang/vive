-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.AddField
import ViveProofs.CoreSyntax.Types.Expression

/-! A list of byte fields is read in source order. Its successful
    fold produces all declared fields, each in bounds and disjoint
    from every other declaration. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields ByteField)
open Header (bind_iff)
open Types (Each)

structure Fields (size : UInt64) (words : List String) (fs : List ByteField) : Prop where
  entries : Each Entry words fs
  fits : ∀ f ∈ fs, Fits size f
  separate : fs.Pairwise Separate

private def Earlier (prior fs : List ByteField) := ∀ a ∈ prior, ∀ b ∈ fs, Separate a b

private theorem combined : Added size prior entry f ∧ Fields size words fs ∧ Earlier (f::prior) fs ↔
    Fields size (entry::words) (f::fs) ∧ Earlier prior (f::fs) := by
  constructor
  · rintro ⟨⟨e,fit,fresh⟩,tail,before⟩
    refine ⟨⟨.cons e tail.entries,?_,.cons (before f (by simp)) tail.separate⟩,?_⟩
    · intro g mem; rcases List.mem_cons.mp mem with rfl | m
      · exact fit
      · exact tail.fits g m
    · intro a old b mem; rcases List.mem_cons.mp mem with rfl | m
      · exact fresh a old
      · exact before a (by simp [old]) b m
  · rintro ⟨⟨entries,fits,pairs⟩,before⟩
    cases entries with
    | cons head rest =>
      obtain ⟨disjoint,tail⟩ := List.pairwise_cons.mp pairs
      refine ⟨⟨head,fits f (by simp),fun a m => before a m f (by simp)⟩,
        ⟨rest,fun b m => fits b (by simp [m]),tail⟩,?_⟩
      intro a old b m
      rcases List.mem_cons.mp old with rfl | prev
      · exact disjoint b m
      · exact before a prev b (by simp [m])

private theorem fold_iff (words : List String) :
    words.foldlM (ByteFields.addField name size) prior = .ok out ↔
      ∃ fs, Fields size words fs ∧ Earlier prior fs ∧ fs.reverse ++ prior = out := by
  induction words generalizing prior with
  | nil =>
    constructor
    · rintro h; cases h
      exact ⟨[],⟨.nil,by simp,.nil⟩,by simp [Earlier],rfl⟩
    · rintro ⟨fs,⟨entries,_,_⟩,_,rfl⟩
      cases entries; rfl
  | cons w ws ih =>
    rw [List.foldlM_cons,bind_iff]
    constructor
    · rintro ⟨_,h,tail⟩
      obtain ⟨f,read,rfl⟩ := added h
      obtain ⟨fs,all,before,eq⟩ := ih.mp tail
      obtain ⟨ok,old⟩ := combined.mp ⟨read,all,before⟩
      exact ⟨f::fs,ok,old,by simpa using eq⟩
    · rintro ⟨fs,all,before,eq⟩
      cases fs with
      | nil => cases all.entries
      | cons f fs =>
        obtain ⟨add,rest,prev⟩ := combined.mpr ⟨all,before⟩
        exact ⟨_,add.read,ih.mpr ⟨fs,rest,prev,by simpa using eq⟩⟩

theorem fields_iff (words : List String) :
    words.foldlM (ByteFields.addField name size) [] = .ok out ↔ Fields size words out.reverse := by
  rw [fold_iff]
  constructor
  · rintro ⟨fs,all,_,rfl⟩
    simpa using all
  · intro h
    exact ⟨out.reverse,h,by simp [Earlier],by simp⟩

theorem Fields.unique (one : Fields n ws a) (two : Fields n ws b) : a = b := by
  have x := (fields_iff (name := "") (out := a.reverse) ws).mpr (by simpa using one)
  have y := (fields_iff (name := "") (out := b.reverse) ws).mpr (by simpa using two)
  simpa using x.symm.trans y

end ViveProofs.CoreSyntax.Physical.Bytes
