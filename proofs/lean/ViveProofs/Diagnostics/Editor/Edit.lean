-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Version
import ViveProofs.Diagnostics.Editor.Position.Map
import ViveProofs.Effects.Api.Edits.Fragment

/-! A checked body edit validates one revision and returns one proposed replacement. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Vive.Editor
open Lean (Json toJson)
open Lean.Lsp (VersionedTextDocumentIdentifier TextEdit Range)
open Returned

/-- Input to the editor's validation of a replacement, up to the
    boundary where it reads the current project. -/
structure Proposal (s : Server) (params : Json) where
  arg : VersionedTextDocumentIdentifier
  file : OpenFile
  current : Current s params arg file
  entry : String
  nameRead : params.getObjValAs? String "entry" = .ok entry
  requested : String
  textRead : params.getObjValAs? String "text" = .ok requested
  range : Range
  body : file.index.bodies[entry]? = some range
  openLine : Bool
  parsed : Vive.Surface.Authoring.fragmentBoundary file.index.doc.path requested = .ok openLine

namespace Proposal

variable (p : Proposal s params)

def doc := p.file.index.doc
def text := p.doc.replacement p.range p.requested p.openLine

theorem boundary : Grammar.Lexer.Boundary p.requested.toList p.openLine :=
  (Effects.Api.Edits.fragment_iff.mp p.parsed).2

def proposed := (Document.applyChange p.doc.map (.rangeChange p.range p.text)).source
def overlay := s.texts.insert p.doc.path p.proposed
def refresh := s.project.mapM (·.refresh p.overlay (some p.doc.path))
def inspect (project : Option Project) := validate (Document.parse p.doc.path p.proposed) p.overlay {s with project}

def edit : TextEdit := {range := p.range,newText := p.text}
def change := Json.mkObj [("textDocument",toJson p.arg),("edits",toJson #[p.edit])]
def reply := Json.mkObj [("documentChanges",toJson #[p.change])]

theorem target : p.overlay[p.doc.path]? = some p.proposed := by simp [overlay]

theorem others {path : String} (diff : p.doc.path ≠ path) : p.overlay[path]? = s.texts[path]? := by
  simp [overlay,Std.HashMap.getElem?_insert,diff]

theorem unique (other : Proposal s params) : p = other := by
  obtain ⟨id,f,h,name,n,text,t,r,dir,flag,parse⟩ := p
  obtain ⟨id',f',h',name',n',text',t',r',dir',flag',parse'⟩ := other
  cases Except.ok.inj (h.request.symm.trans h'.request)
  cases Except.ok.inj (h.lookup.symm.trans h'.lookup)
  cases Except.ok.inj (n.symm.trans n')
  cases Except.ok.inj (t.symm.trans t')
  cases Option.some.inj (dir.symm.trans dir')
  cases Except.ok.inj (parse.symm.trans parse')
  rfl

def result (i : Index) : IO Json := do
  if let some e := i.error then throw (IO.userError e)
  return p.reply

/-- The pending proposal fixes every operation in the remaining
    request, including the overlay used for both validation steps. -/
theorem action : s.bodyEdit params = (p.refresh >>= fun project => p.inspect project >>= p.result) := by
  simp only [Server.bodyEdit,p.current.accepted,p.nameRead,p.textRead,p.body,p.parsed,IO.ofExcept,proceed,Position.snapshot]
  rfl

end Proposal

theorem proposed (run : Returned (s.bodyEdit params) start answer stop) : Nonempty (Proposal s params) := by
  obtain ⟨⟨arg,file⟩,_,version,rest⟩ := then_.mp run
  have current := (versioned_iff.mp version).1
  obtain ⟨name,nameRead,rest⟩ := before.mp rest
  obtain ⟨text,textRead,rest⟩ := before.mp rest
  split at rest <;> try contradiction
  rename_i range body
  obtain ⟨flag,parsed,_⟩ := before.mp rest
  exact ⟨⟨arg,file,current,name,nameRead,text,textRead,range,body,flag,parsed⟩⟩

structure Validated (p : Proposal s params) (start stop : IO.RealWorld) where
  middle : IO.RealWorld
  project : Option Project
  refreshed : Returned p.refresh start project middle
  index : Index
  validated : Returned (p.inspect project) middle index stop
  admitted : index.error = none

private theorem result_iff (p : Proposal s params) (i : Index) :
    Returned (p.result i) start value stop ↔ i.error = none ∧ value = p.reply ∧ start = stop := by
  unfold Proposal.result
  cases i.error <;> simp [impossible,eq_comm]

theorem Proposal.checked_iff (p : Proposal s params) :
    Returned (s.bodyEdit params) start answer stop ↔ Nonempty (Validated p start stop) ∧ answer = p.reply := by
  rw [p.action,then_]
  constructor
  · rintro ⟨project,middle,read,valid⟩
    obtain ⟨index,final_,inspect,ok⟩ := then_.mp valid
    obtain ⟨ready,answer,rfl⟩ := (result_iff ..).mp ok
    exact ⟨⟨⟨middle,project,read,index,inspect,ready⟩⟩,answer⟩
  · rintro ⟨⟨check⟩,rfl⟩
    refine ⟨_,_,check.refreshed,then_.mpr ⟨_,_,check.validated,?_⟩⟩
    exact (result_iff ..).mpr ⟨check.admitted,rfl,rfl⟩

/-- A successful body-edit query has a unique versioned replacement
    and successful project and document validation of its draft. -/
theorem bodyEdit_iff {s : Server} : Returned (s.bodyEdit params) start answer stop ↔
    ∃ p : Proposal s params, Nonempty (Validated p start stop) ∧ answer = p.reply := by
  constructor
  · intro run
    obtain ⟨p⟩ := proposed run
    exact ⟨p,p.checked_iff.mp run⟩
  · rintro ⟨p,ready⟩
    exact p.checked_iff.mpr ready

end ViveProofs.Diagnostics.Editor
