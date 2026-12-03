-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Linked

/-! Projection facts for the records returned by the typed frontend.
    These apply after inference to every record in a linked program. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core (Record Field)
open Vive.Frontend (RecordSource)
open Vive.Source (RecordMembers)

theorem Read.alignment (h : Read scope raw out) (at_ : out.alignment = some n) :
    ∃ m text, Members raw.fields m ∧ m.alignment = some text ∧ Aligned text n := by
  cases h with
  | interface _ i => obtain ⟨_,_,_,_,_,rfl⟩ := i; cases at_
  | @data m a _ parts attrs layout =>
    cases layout with
    | variant => cases at_
    | product =>
      change a.alignment = some n at at_
      have selected := attrs.aligned
      rw [at_] at selected
      generalize e : m.alignment = x at selected
      cases selected with | some ok => exact ⟨m,_,parts,e,ok⟩

theorem Read.visible (h : Read scope raw out) : out.readableFields.Sublist (out.fields.map Field.name) := by
  cases h with
  | interface _ i => obtain ⟨_,_,_,_,_,rfl⟩ := i; exact .slnil
  | data _ _ _ layout =>
    cases layout with
    | variant => exact List.nil_sublist _
    | product _ items _ => exact items.visible

theorem Read.distinctUses (h : Read scope raw out) : out.derives.Nodup := by
  cases h with
  | interface _ i => obtain ⟨_,_,_,_,_,rfl⟩ := i; exact .nil
  | data _ _ attrs layout =>
    obtain ⟨_,none⟩ | ⟨_,_,ok⟩ := attrs.derives
    · cases layout <;> simp [RecordSource.variant,RecordSource.product,RecordSource.common,none]
    · cases layout <;> exact ok

theorem Read.variant (h : Read scope raw out) (tag : raw.isVariant) :
    ∃ m a arms, Members raw.fields m ∧ Attributes scope raw m a ∧ Cases scope raw m.fields arms ∧
      out = raw.variant a arms ∧ arms ≠ [] := by
  cases h with
  | interface _ i =>
    obtain ⟨_,_,valid,_⟩ := i
    simp [Borrowed,tag] at valid
  | data _ parts attrs layout =>
    cases layout with
    | variant _ cases_ => exact ⟨_,_,_,parts,attrs,cases_,rfl,cases_.nonempty⟩
    | product plain => contradiction

theorem Fields.origin (h : Fields scope raw ws flags fs rs) (mem : f ∈ fs) :
    ∃ word ∈ ws, ∃ s, SlotForm scope raw word s ∧ s.name = f.name ∧ s.ty = f.ty := by
  induction h with
  | done => simp at mem
  | flag _ _ _ ih =>
    obtain ⟨x,hit,next⟩ := ih mem
    exact ⟨x,.tail _ hit,next⟩
  | field _ item _ ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,.head _,_,item,rfl,rfl⟩
    · obtain ⟨x,hit,next⟩ := ih m
      exact ⟨x,.tail _ hit,next⟩

theorem Source.host (h : Source path ln r) :
    (ln.words.head? = some "host" ↔ r.isHostView) ∧ (r.isHostView → r.isVariant = false) := by
  obtain ⟨mods,k,tail,valid,words,_,_,_,_,_,_,_,rfl⟩ := h
  cases mods <;> cases k <;> simp_all [Modifiers.allowed,Modifiers.text,Modifiers.words,Kind.word,build]

theorem Produced.host (h : Produced scope path ln out) : ln.words.head? = some "host" ↔ out.isHostView := by
  obtain ⟨r,src,read⟩ := h
  obtain ⟨source,normal⟩ := src.host
  rw [source]
  cases read with
  | interface _ i =>
    obtain ⟨_,_,valid,_,_,rfl⟩ := i
    simp [Borrowed] at valid
    simp [valid.2.2.2.1]
  | data _ _ _ layout =>
    cases layout with
    | variant t _ =>
      constructor
      · intro view
        rw [normal view] at t
        contradiction
      · intro owner; contradiction
    | product => rfl

theorem linked_host (h : Vive.Frontend.declarations ms = .ok out) :
    (∃ r ∈ out.program.records, r.isHostView) ↔ ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, d.header.words.head? = some "host" := by
  obtain ⟨scope,rows⟩ := collection h
  constructor
  · rintro ⟨r,mem,flag⟩
    obtain ⟨m,unit,d,src,read⟩ := rows.member_iff.mp mem
    exact ⟨m,unit,d,src,read.host.mpr flag⟩
  · rintro ⟨m,unit,d,src,flag⟩
    have head : Start d.header.words := by
      cases ws : d.header.words with
      | nil => simp [ws] at flag
      | cons w rest =>
        simp [ws] at flag
        subst w
        exact ⟨.plain,.host,rest,True.intro,rfl⟩
    obtain ⟨r,mem,read⟩ := rows.each.left ((selected _).mpr ⟨m,unit,d,src,head,rfl⟩)
    exact ⟨r,mem,read.host.mp flag⟩

end ViveProofs.CoreSyntax.Physical.Nominal
