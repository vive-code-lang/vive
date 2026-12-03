-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Expression

/-! A source-ordered fold of declarations that checks the newly
    parsed value against every earlier value. -/
namespace ViveProofs.CoreSyntax.Physical
open Header (bind_iff)
open Types (Each)

structure Series (form : α → β → Prop) (valid : β → Prop) (apart : β → β → Prop)
    (words : List α) (fs : List β) : Prop where
  entries : Each form words fs
  fits : ∀ f ∈ fs, valid f
  separate : fs.Pairwise apart

namespace Series
variable {form : α → β → Prop} {valid : β → Prop} {apart : β → β → Prop}
  {step : List β → α → Except String (List β)}

def Accept (form : α → β → Prop) (valid : β → Prop) (apart : β → β → Prop)
    (prior : List β) (word : α) (f : β) := form word f ∧ valid f ∧ ∀ g ∈ prior, apart g f

def Reader (step : List β → α → Except String (List β)) (form : α → β → Prop)
    (valid : β → Prop) (apart : β → β → Prop) := ∀ prior word out, step prior word = .ok out ↔
      ∃ f, Accept form valid apart prior word f ∧ out = f::prior

private def Earlier (apart : β → β → Prop) (prior fs : List β) := ∀ a ∈ prior, ∀ b ∈ fs, apart a b

private theorem combined : Accept form valid apart prior entry f ∧ Series form valid apart words fs ∧ Earlier apart (f::prior) fs ↔
    Series form valid apart (entry::words) (f::fs) ∧ Earlier apart prior (f::fs) := by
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

private theorem fold_iff (reads : Reader step form valid apart) (words : List α) :
    words.foldlM step prior = .ok out ↔
      ∃ fs, Series form valid apart words fs ∧ Earlier apart prior fs ∧ fs.reverse ++ prior = out := by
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
      obtain ⟨f,read,rfl⟩ := (reads ..).mp h
      obtain ⟨fs,all,before,eq⟩ := ih.mp tail
      obtain ⟨ok,old⟩ := combined.mp ⟨read,all,before⟩
      exact ⟨f::fs,ok,old,by simpa using eq⟩
    · rintro ⟨fs,all,before,eq⟩
      cases fs with
      | nil => cases all.entries
      | cons f fs =>
        obtain ⟨add,rest,prev⟩ := combined.mpr ⟨all,before⟩
        exact ⟨_,(reads ..).mpr ⟨_,add,rfl⟩,ih.mpr ⟨fs,rest,prev,by simpa using eq⟩⟩

theorem read_iff (reads : Reader step form valid apart) (words : List α) :
    words.foldlM step [] = .ok out ↔ Series form valid apart words out.reverse := by
  rw [fold_iff reads]
  constructor
  · rintro ⟨fs,all,_,rfl⟩
    simpa using all
  · intro h
    exact ⟨out.reverse,h,by simp [Earlier],by simp⟩

end Series
end ViveProofs.CoreSyntax.Physical
