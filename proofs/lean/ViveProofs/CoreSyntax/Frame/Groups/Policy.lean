-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Plan

/-! A source-spellable branded argument from another file is an
    exposed word field. The original field occurrence, nominal
    identity and live mask are available for every expanded formal. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame Use)
open Vive.Core.IR (FieldIdentity)
open Vive.Source (Formal Signature)
open Vive.Frontend.Layouts (hiddenName)

def Public (path : String) (f : Frame) (x : Vive.SourceSlots.Field) := f.origin = path ∨ x.name ∈ f.exposed

def Policy (path : String) (f : Frame) (x : Vive.SourceSlots.Field) (name : String) :=
  (Public path f x ∧ name = x.name) ∨ (¬Public path f x ∧ name = hiddenName f.key x.name)

def OriginAt (fs : List Frame) (id_ : FieldIdentity) (u : Use) (x : Vive.SourceSlots.Field) :=
  (∃ w, Chosen fs w u) ∧ id_.frame = u.frame.name ∧ id_.owner = u.frame.origin ∧ u.frame.fields[id_.index]? = some x

theorem OriginAt.source (h : OriginAt fs id_ u x) (ok : Collection ms fs) : Origin ms u.frame := by
  obtain ⟨⟨_,chosen⟩,_⟩ := h
  exact (chosen.original ok).1

def Authored (fs : List Frame) (file : String) (f : Formal) (id_ : FieldIdentity) :=
  ∃ u x, OriginAt fs id_ u x ∧ f.type = x.type ∧ f.live = occupancy u x ∧ Policy file u.frame x f.name

def Fields (sig : Signature) := ∀ f ∈ sig.entry, WellFormed f

def Unbranded (sig : Signature) := ∀ f, Vive.Source.Field.slot f ∈ sig.entry → f.brand = none

theorem Expansion.policy (ex : Expansion fs path p q ns) (source : Unbranded p.frame)
    (h : f ∈ q.frame.formals) (tag : f.brand = some id_) : Authored fs path f id_ := by
  have fresh : Vive.Source.Field.slot f ∉ p.frame.entry := by
    intro raw
    rw [source _ raw] at tag
    cases tag
  rcases ex with ⟨_,rfl,_⟩ | ⟨_,_,shape,rfl,row,_⟩
  · exact (fresh (Layouts.Index.formal_iff.mp h)).elim
  have entry := Entry.of_parts shape row
  obtain ⟨w,u,i,x,_,chosen,hit,eq⟩ := (entry.origin (Layouts.Index.formal_iff.mp h)).resolve_left fresh
  cases Vive.Source.Field.slot.inj eq
  cases Option.some.inj tag
  refine ⟨u,x,⟨⟨w,chosen⟩,rfl,rfl,hit⟩,rfl,rfl,?_⟩
  by_cases own : u.frame.origin = path <;> by_cases seen : x.name ∈ u.frame.exposed <;>
    simp [Policy,Public,formal,binding,Vive.Frontend.Layouts.physical,Vive.FrameSyntax.Frame.hides,own,seen]

theorem Policy.spellable (p : Policy file fr x name) (h : name ∈ Vive.Source.tokens src) :
    Public file fr x ∧ name = x.name := by
  rcases p with valid | ⟨_,rfl⟩
  · exact valid
  · exact False.elim (unspellable _ _ _ h)

theorem OriginAt.exposed (from_ : OriginAt fs id_ u x) (schemas : Collection ms fs) (foreign : id_.owner ≠ file)
    (available : Public file u.frame x) : x.name ∈ u.frame.exposed ∧ x.type = some "word" := by
  have no : u.frame.origin ≠ file := from_.2.2.1 ▸ foreign
  have visible := available.resolve_left no
  have ok := (from_.source schemas).ready
  exact ⟨visible,ok.toProper.exposure (List.mem_of_getElem? from_.2.2.2) visible⟩

theorem Authored.foreign (h : Authored fs file f id_) (schemas : Collection ms fs) (external : id_.owner ≠ file)
    (lex : f.name ∈ Vive.Source.tokens source) :
    ∃ u x, OriginAt fs id_ u x ∧ x.name = f.name ∧ x.name ∈ u.frame.exposed ∧ x.type = some "word" ∧ f.type = some "word" := by
  obtain ⟨u,x,pos,ty,_,policy⟩ := h
  obtain ⟨available,same⟩ := policy.spellable lex
  obtain ⟨seen,word⟩ := pos.exposed schemas external available
  exact ⟨_,_,pos,same.symm,seen,word,ty.trans word⟩

theorem Expansion.foreign (ex : Expansion fs path p q ns) (schemas : Collection ms fs) (source : Fields p.frame)
    (h : f ∈ q.frame.formals) (tag : f.brand = some id_)
    (external : id_.owner ≠ path) (lex : f.name ∈ Vive.Source.tokens text) :
    ∃ u x, OriginAt fs id_ u x ∧ x.name = f.name ∧ x.name ∈ u.frame.exposed ∧ x.type = some "word" ∧ f.type = some "word" :=
  (ex.policy (fun _ at_ => (source _ at_).2) h tag).foreign schemas external lex

end ViveProofs.CoreSyntax.Schemas.Groups

