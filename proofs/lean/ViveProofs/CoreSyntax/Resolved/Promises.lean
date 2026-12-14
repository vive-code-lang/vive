-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Resolved.Outputs

/-! Result frame guarantees derived from the source mentions. -/

namespace ViveProofs.CoreSyntax.Resolved
open Vive.Core

theorem Mentions.fromSource (mentions : Mentions resolve params args tokens slots)
    (member : (name,live) ∈ slots) :
    ∃ token ∈ tokens, Mention resolve params args token name live := by
  induction mentions with
  | nil => cases member
  | grant _ _ ih =>
    obtain ⟨tok,h,m⟩ := ih member
    exact ⟨tok,.tail _ h,m⟩
  | slot _ item _ _ ih =>
    rcases List.mem_cons.mp member with e | h
    · cases e
      exact ⟨_,.head _,item⟩
    · obtain ⟨tok,h,m⟩ := ih h
      exact ⟨tok,.tail _ h,m⟩

theorem published_iff : name ∈ published slots ↔ (name,true) ∈ slots := by
  rw [published, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n,b⟩,mem,emit⟩
    cases b
    · contradiction
    · cases emit; exact mem
  · intro found
    exact ⟨_,found,rfl⟩

private theorem Mentions.distinct (h : Mentions resolve params args words refs) : (published refs).Nodup := by
  induction h with
  | nil => exact .nil
  | grant _ _ ih => exact ih
  | @slot tok name live _ slots _ _ once _ ih =>
    cases live
    · simpa [published] using ih
    · change (name :: published slots).Nodup
      refine List.nodup_cons.mpr ⟨?_,ih⟩
      intro seen
      exact once (List.mem_map.mpr ⟨_,published_iff.mp seen,rfl⟩)

theorem Outputs.distinct (out : Outputs resolve params args exit live) : live.Nodup := by
  obtain ⟨slots,h,unique,fresh,rfl⟩ := out
  refine List.pairwise_append.mpr ⟨unique,h.distinct,?_⟩
  rintro n input _ emitted rfl
  exact fresh n (List.mem_map_of_mem (published_iff.mp emitted)) input

theorem Outputs.known (out : Outputs resolve params args exit live) (member : name ∈ live) :
    ∃ a ∈ args, a.name = name := by
  obtain ⟨_,h,_,_,rfl⟩ := out
  rcases List.mem_append.mp member with input | emitted
  · obtain ⟨_,a,mem,_,eq⟩ := inherited_iff.mp input
    exact ⟨a,mem,eq⟩
  · obtain ⟨_,_,_,a,_,found,_⟩ := h.fromSource (published_iff.mp emitted)
    exact ⟨a,List.mem_of_find?_eq_some found,by simpa using List.find?_some found⟩

theorem Outputs.retains (out : Outputs resolve params args exit live)
    (keep : exit.inheritEntry) (mem : a ∈ args) (active : a.live) : a.name ∈ live := by
  obtain ⟨_,_,_,_,rfl⟩ := out
  exact List.mem_append_left _ (inherited_iff.mpr ⟨keep,a,mem,active,rfl⟩)

theorem Declared.loan (d : Declared resolve params kind arg)
    (named : Annotation kind spelling (some origin)) :
    arg.origins = some origin ∧ resolve params spelling = .ok arg.ty := by
  obtain ⟨_,raw,source,parsed,ty,same⟩ := d
  have eq := (annotation_iff (name := arg.name)).mpr parsed
  rw [annotation_iff.mpr named] at eq
  cases eq
  exact ⟨same.resolve_left (by simp),ty⟩

/-- Every explicit loan in the token list names the source retained
    by the formal on that edge. -/
theorem Outputs.origin {origin : LoanOrigin String} (out : Outputs resolve params args exit live)
    (written : token ∈ exit.fields) (formal : token.startsWith "@" = false)
    (typed : ResultToken token name (some kind)) (value : kind ≠ "vacant")
    (loan : Annotation kind spelling (some origin)) :
    name ∈ live ∧ ∃ a ∈ args, a.name = name ∧ a.origins = some origin ∧ resolve params spelling = .ok a.ty := by
  obtain ⟨_,h,_,_,rfl⟩ := out
  obtain ⟨_,_,member,_,a,annotation,found,occupied⟩ := h.occurs written formal
  have same := (exitSlot_iff.mpr typed).symm.trans (exitSlot_iff.mpr annotation)
  cases same
  simp only [Occupied, if_neg value] at occupied
  obtain ⟨rfl,decl⟩ := occupied
  exact ⟨List.mem_append_right _ (published_iff.mpr member), a, List.mem_of_find?_eq_some found,
    by simpa using List.find?_some found, decl.loan loan⟩

end ViveProofs.CoreSyntax.Resolved
