-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Archive.Collection
import ViveProofs.Inference.Package.Archive.Inputs

/-! Trace each required scheme from an authored public declaration
    through the producer's logical API to its consumer's parser.
    The declaration's source interval determines the transported
    string even when other declarations share the document. -/

namespace ViveProofs.Inference.Package.Archive

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Interface SourceScheme schemeRow isolatedScheme)
open Parser.Declarations (Document parseModule_document_iff)

/-- A parsed declaration, its original character interval and the
    result of checking the isolated definition. -/
structure Origin (path text : String) (src : ParsedModule) (d : Decl) (gap : List Char) (t : SourceScheme) : Prop where
  declared : d ∈ src.declarations
  window : ∃ pre post, Region text d pre gap post
  unit : t.unit = isolatedScheme src d
  source : t.source = definition src gap
  checked : ∃ f b, Contract d f b ∧ Accepted path t.unit d f b t.requirements

private theorem Origin.of_payload (parsed : Document path text role src) (mem : d ∈ src.declarations)
    (valid : Payload path (Authoring.Document.ofString text) src d t) : ∃ gap, Origin path text src d gap t := by
  obtain ⟨f,b,c,_⟩ := valid.2.2
  obtain ⟨pre,gap,post,h,issue⟩ := parsed_payload parsed mem c
  obtain ⟨unit,text,ok⟩ := (issue t).mp ((payload_iff ..).mpr valid)
  exact ⟨gap,mem,⟨pre,post,h⟩,unit,text,f,b,c,ok⟩

private theorem Origin.posted (h : Origin path text src d gap t) : Posted src path true text d d.name.text t := by
  obtain ⟨f,b,c,ok⟩ := h.checked
  obtain ⟨pre,post,r⟩ := h.window
  refine ⟨⟨rfl,c.2.1,f,c.1,by simp [c.2.2.1.1]⟩,rfl,h.unit,?_,f,b,c,ok⟩
  rw [h.source,←Package.text_iff path]
  exact r.copy src path

def New (path text : String) (src : ParsedModule) (k : String) (t : SourceScheme) :=
  ∃ d gap, d.name.text = k ∧ Origin path text src d gap t

theorem lookup (parse : parseModule path text role = .ok src) (read : Interface.collect m src path true text = .ok n)
    (k : String) (t : SourceScheme) : n.schemes[k]? = some t ↔ m.schemes[k]? = some t ∨ New path text src k t := by
  rw [(collected read).lookup]
  apply or_congr_right
  constructor
  · rintro ⟨d,mem,_,eq,h⟩
    obtain ⟨gap,r⟩ := Origin.of_payload (parseModule_document_iff.mp parse) (Array.mem_toList.mp mem) h
    exact ⟨d,gap,eq,r⟩
  · rintro ⟨d,gap,rfl,r⟩
    exact ⟨d,Array.mem_toList.mpr r.declared,r.posted⟩

structure Issued (producer : Interface) (path text : String) (src : ParsedModule)
    (d : Decl) (gap : List Char) (t : SourceScheme) : Prop extends Origin path text src d gap t where
  stored : producer.schemes[d.name.text]? = some t

theorem issue (parse : parseModule path text role = .ok src) (read : Interface.collect m src path true text = .ok n)
    (mem : d ∈ src.declarations) (want : Wanted true d) : ∃ gap t, Issued n path text src d gap t := by
  obtain ⟨t,valid,hit⟩ := (collected read).issued (Array.mem_toList.mpr mem) want
  obtain ⟨gap,r⟩ := Origin.of_payload (parseModule_document_iff.mp parse) mem valid
  exact ⟨gap,t,r,hit⟩

theorem Issued.emitted (h : Issued m p text u d gap t) :
    Present m.api (schemeRow m.origin d.name.text (definition u gap)) := by
  rw [←h.source]
  exact (present ..).mpr ⟨_,_,h.stored,rfl⟩

theorem Issued.readback (h : Issued m p text u d gap t) (load : Interface.fromApi m.api = .ok n) :
    ∃ d' t', Rechecked m n d.name.text (definition u gap) d' t' := by
  rw [←h.source]
  exact Archive.readback h.stored load

private theorem definition_inj {u v : ParsedModule} (module_ : u.name.text = v.name.text)
    (eq : definition u xs = definition v ys) : xs = ys := by
  unfold definition wrap at eq
  rw [module_] at eq
  have h := congrArg String.toList eq
  change (_ ++ statement xs) ++ _ = (_ ++ statement ys) ++ _ at h
  simp only [List.append_left_inj,List.append_right_inj,statement] at h
  exact h

/-- Editing any character between the public keyword and the
    closing brace changes the actual logical API. -/
theorem Issued.differs (a : Issued m p text u d xs t) (b : Issued n q text' v e ys t')
    (same : u.name.text = v.name.text) (key : d.name.text = e.name.text) (edit : xs ≠ ys) : m.api ≠ n.api := by
  have right := b.stored
  rw [←key] at right
  refine changed a.stored right ?_
  rw [a.source,b.source]
  exact fun eq => edit (definition_inj same eq)

end ViveProofs.Inference.Package.Archive
