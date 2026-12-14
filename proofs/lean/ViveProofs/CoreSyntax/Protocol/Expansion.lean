-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Authority
import ViveProofs.CoreSyntax.Frame.Groups.Literal
import ViveProofs.CoreSyntax.Frame.Groups.Policy

/-! A group adds the selected member slots to the physical
    inventory. The ordered protocol words on each boundary
    survive that expansion, including inherited entry grants. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Source (Field Formal Signature)
open Schemas Schemas.Groups

theorem slot_tag (x : Formal) : (Field.slot x).entryToken.startsWith "@" = x.name.startsWith "@" := by
  unfold Field.entryToken
  dsimp only
  split
  · exact leading _ _
  · rfl

theorem lexical (src : Fields s) : Lexical s := by
  intro f mem
  have good := src _ mem
  cases f with
  | capability w => exact ⟨fun _ => ⟨w,rfl⟩,fun _ => marker.mpr good⟩
  | group w =>
    have m : w.toList.head? = some '%' := good
    simp only [Field.entryToken,marker,m]
    simp
  | slot x =>
    have some_ := (Schemas.Groups.individual x good.1).2
    have not_ : ¬ (Field.slot x).entryToken.startsWith "@" := by
      intro bad
      have no := (Schemas.Groups.capability (marker.mp bad)).2
      rw [some_] at no
      cases no
    simp [not_]

private theorem preserves {rule : α → List α → Prop} (change_ : Layouts.Segments rule xs ys)
    (observe : List α → List β) (add : ∀ as bs, observe (as ++ bs) = observe as ++ observe bs)
    (item : ∀ x zs, rule x zs → observe zs = observe [x]) : observe ys = observe xs := by
  obtain ⟨parts,matches_,rfl⟩ := change_
  induction matches_ with
  | nil => rfl
  | cons here _ ih => rw [List.flatten_cons,add,item _ _ here,ih,←add]; rfl

private theorem labels (e : Schemas.Groups.Entry fs ns xs ys) : identities ys = identities xs := by
  refine preserves e identities (fun _ _ => List.filterMap_append) ?_
  intro x zs item
  cases x with
  | slot | capability => rw [show zs = [_] from item]
  | group w =>
    rcases item with ⟨u,_,rfl⟩ | ⟨_,_,rfl⟩
    · unfold identities fields
      generalize u.frame.fields.zipIdx = vs
      induction vs with
      | nil => rfl
      | cons p vs ih => cases p; exact ih
    · rfl

private theorem plain (ns : Option String) (fr : Vive.FrameSyntax.Frame) (valid : Header.Name n) :
    (binding ns fr n).startsWith "@" = false := by
  unfold binding Vive.Frontend.Layouts.physical
  split
  · apply Bool.eq_false_iff.mpr
    intro hit
    have := marker.mp hit
    simp [Vive.Frontend.Layouts.hiddenName,String.toList] at this
    cases this
  · exact (valid.unmarked (after := []) (by simp)).1

theorem grouped_lexical (schemas : Collection ms fs) (source : Lexical s)
    (e : Schemas.Groups.Entry fs ns s.entry t.entry) : Lexical t := by
  intro item mem
  rcases e.origin mem with prior | ⟨_,u,_,_,_,use_,at_,rfl⟩
  · exact source _ prior
  have name_ := (use_.original schemas).1.ready.toProper.fields _ (List.mem_of_getElem? at_)
  simp [slot_tag,formal,plain ns u.frame name_]

private theorem projected (proper : Proper (u : Vive.FrameSyntax.Use).frame) :
    signs (projection ns u) = [] := by
  unfold signs matching
  rw [List.filter_eq_nil_iff]
  intro word mem
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
  simp [Schemas.Groups.spelled,leading,plain ns u.frame (proper.fields _ (List.mem_filter.mp m).1)]

private theorem output (schemas : Collection ms fs)
    (e : Output fs who ns x y) : SameExit x y := by
  obtain ⟨ws,parts,rfl⟩ := e
  refine ⟨rfl,(preserves parts signs (fun _ _ => List.filter_append ..) ?_).symm⟩
  intro w zs part
  rcases part with ⟨u,use_,_,rfl⟩ | ⟨_,_,rfl⟩
  · have off : w.startsWith "@" = false := Bool.eq_false_iff.mpr fun h => (capability (marker.mp h)).1 use_.marker
    rw [projected (ns := ns) (use_.original schemas).1.ready.toProper]
    simp [signs,matching,off]
  · rfl

theorem expansion (schemas : Collection ms fs) (source : Fields p.frame) (apply_ : Expansion fs path p q ns) :
    Lexical q.frame ∧ SameMarkers p.frame q.frame := by
  have before := lexical source
  rcases apply_ with ⟨_,rfl,_⟩ | ⟨_,layout,shape,names,entry,yes,no,_⟩
  · exact ⟨before,.refl _⟩
  have after := grouped_lexical schemas before entry
  exact ⟨after,.lists before after (labels entry).symm (output schemas yes) (output schemas no)⟩

end ViveProofs.CoreSyntax.Protocol
