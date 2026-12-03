-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.First

/-! A source-spellable branded argument from another file is an
    exposed word field. The original field occurrence, nominal
    identity and live mask are available for every expanded formal. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame Use)
open Vive.Core.IR (FieldIdentity)
open Vive.Source (Formal Signature)
open Vive.Frontend.Layouts (groupNames hiddenName memberType)
open Layouts (Matches)

def Public (path : String) (f : Frame) (x : Vive.SourceSlots.Field) := f.origin = path ∨ x.name ∈ f.exposed

def Policy (path : String) (f : Frame) (x : Vive.SourceSlots.Field) (name : String) :=
  (Public path f x ∧ name = x.name) ∨ (¬Public path f x ∧ name = hiddenName x.name)

def OriginAt (fs : List Frame) (id_ : FieldIdentity) (u : Use) (x : Vive.SourceSlots.Field) :=
  (∃ w, Chosen fs w u) ∧ id_.frame = u.frame.name ∧ id_.owner = u.frame.origin ∧ u.frame.fields[id_.index]? = some x

theorem OriginAt.source (h : OriginAt fs id_ u x) (ok : Collection ms fs) : Origin ms u.frame := by
  obtain ⟨⟨_,chosen⟩,_⟩ := h
  exact (chosen.original ok).1

def Authored (fs : List Frame) (file : String) (f : Formal) (id_ : FieldIdentity) :=
  ∃ u x, OriginAt fs id_ u x ∧ f.type = memberType x.kind ∧ f.live = occupancy u x ∧ Policy file u.frame x f.name

def Fields (sig : Signature) := ∀ f ∈ sig.entry, WellFormed f

private theorem mapped {f : Formal} {vals : List Formal} {who : Vive.FrameCalls.Proc} (schemas : Collection ms fs) (member : f ∈ vals)
    (id_ : f.brand = some tag) (pairs : Matches (Trace fs (groupNames fs who)) who.slots vals)
    (unique : (vals.map Formal.name).Nodup) : Authored fs who.origin f tag := by
  obtain ⟨s,hit,trace⟩ := pairs.member member
  cases trace with
  | plain _ own => rw [own] at id_; cases id_
  | @member word u i x selected at_ =>
    cases Option.some.inj id_
    have prior := first_tagged pairs unique _ hit (by simp [slotAt])
    have frame : u.frame ∈ fs := by obtain ⟨_,_,mem,_⟩ := selected; exact mem
    refine ⟨u,x,⟨⟨_,selected⟩,rfl,rfl,at_⟩,(typed _).symm,rfl,?_⟩
    by_cases allowed : Allowed who u.frame x
    · refine .inl ⟨allowed,?_⟩
      simp [formal,binding,disclosed schemas frame at_ prior allowed]
    · refine .inr ⟨allowed,?_⟩
      simp [formal,binding,inaccessible schemas frame prior allowed]

theorem Expansion.policy (ex : Expansion fs path p q ns) (schemas : Collection ms fs) (source : Fields p.frame)
    (distinct_ : (q.frame.formals.map Formal.name).Nodup) (h : f ∈ q.frame.formals) (tag : f.brand = some id_) :
    Authored fs path f id_ := by
  rcases ex with ⟨_,rfl,_⟩ | ⟨_,layout,shape,ns_,entry,_⟩
  · have none_ := (source _ (Layouts.Index.formal_iff.mp h)).2
    rw [none_] at tag
    cases tag
  · let who := caller path p layout
    have names : ns = groupNames fs who := ns_.trans (table fs who).symm
    rw [names] at entry
    have match_ : Matches (Trace fs (groupNames fs who)) who.slots q.frame.formals := mirrored schemas source shape entry
    exact mapped schemas h tag match_ distinct_

theorem Policy.spellable (p : Policy file fr x name) (h : name ∈ Vive.Source.tokens src) :
    Public file fr x ∧ name = x.name := by
  rcases p with valid | ⟨_,rfl⟩
  · exact valid
  · exact False.elim (unspellable _ _ h)

theorem OriginAt.exposed (from_ : OriginAt fs id_ u x) (schemas : Collection ms fs) (foreign : id_.owner ≠ file)
    (available : Public file u.frame x) : x.name ∈ u.frame.exposed ∧ x.kind = .word := by
  have no : u.frame.origin ≠ file := from_.2.2.1 ▸ foreign
  have visible := available.resolve_left no
  have ok := (from_.source schemas).ready
  exact ⟨visible,ok.toProper.exposure (List.mem_of_getElem? from_.2.2.2) visible⟩

theorem Authored.foreign (h : Authored fs file f id_) (schemas : Collection ms fs) (external : id_.owner ≠ file)
    (lex : f.name ∈ Vive.Source.tokens source) :
    ∃ u x, OriginAt fs id_ u x ∧ x.name = f.name ∧ x.name ∈ u.frame.exposed ∧ x.kind = .word ∧ f.type = some "word" := by
  obtain ⟨u,x,pos,ty,_,policy⟩ := h
  obtain ⟨available,same⟩ := policy.spellable lex
  obtain ⟨seen,word⟩ := pos.exposed schemas external available
  exact ⟨_,_,pos,same.symm,seen,word,by rw [ty,word]; rfl⟩

theorem Expansion.foreign (ex : Expansion fs path p q ns) (schemas : Collection ms fs) (source : Fields p.frame)
    (distinct_ : (q.frame.formals.map Formal.name).Nodup) (h : f ∈ q.frame.formals) (tag : f.brand = some id_)
    (external : id_.owner ≠ path) (lex : f.name ∈ Vive.Source.tokens text) :
    ∃ u x, OriginAt fs id_ u x ∧ x.name = f.name ∧ x.name ∈ u.frame.exposed ∧ x.kind = .word ∧ f.type = some "word" :=
  (ex.policy schemas source distinct_ h tag).foreign schemas external lex

end ViveProofs.CoreSyntax.Schemas.Groups

