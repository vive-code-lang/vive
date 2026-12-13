-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Solver
import ViveProofs.Inference.Origins.Original

/-! The direct go-to-definition result belongs to an original declaration parsed from the exact client buffer. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Vive.Surface (ModuleGraph Frontend CheckedFunction)
open ViveProofs.Inference
open Origins (SourceAt Local Edge)
open Lean (toJson)
open State (Observed)

theorem same_graph (ok : Frontend.admit graph provider opts = .ok front) : front.graph = graph := by
  unfold Frontend.admit at ok
  repeat' first
    | (cases Except.ok.inj ok; rfl)
    | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    | split at ok

/-- A lexical path for the selected occurrence in the original tree
    read from the document, at the checked worker's declaration site. -/
def InDocument (text : String) (worker : CheckedFunction) (k : Origins.Key) (token : Vive.Surface.Token) :=
  ∃ path m frame, ViveProofs.Parser.Modules.Document worker.path text path m frame ∧
    ∃ d ∈ m.declarations, d.name.toSite = worker.decl.name.toSite ∧ Edge d k token

theorem Bound.local (b : Bound d worker pos sym) : Local worker (b.line,b.column) b.token :=
  ⟨b.binding,b.located,b.separate⟩

def Bound.original (b : Bound d worker pos sym) := InDocument d.map.source worker (b.line,b.column) b.token

theorem document_origin (load_ : Returned (load d tab) u g v) (name : worker.path = g.modules[0]!.label)
    (source : SourceAt g worker.path worker.decl.name.toSite k t) : InDocument d.map.source worker k t := by
  obtain ⟨h⟩ := Lexical.loaded load_
  obtain ⟨first,at_,label,_,_⟩ := h.first
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp at_
  rw [getElem!_pos g.modules 0 bound,eq,label] at name
  obtain ⟨u,mem,which,dcl,seen,site,ref⟩ := source
  have text : u.source = d.map.source := h.preferred mem (by simp [Lexical.expected,Lexical.replacement,which,name])
  obtain ⟨fr,form⟩ := (documents load_).syntax_ u mem
  rw [text,which] at form
  exact ⟨_,_,fr,form,dcl,seen,site,ref⟩

theorem direct_origin (read : Returned (load d tab) u g v)
    (check : Returned (Vive.Surface.Program.ofGraph g opts session?) v prog w)
    (owner : owned prog fn) (binding : Bound d fn pos sym) : binding.original := by
  obtain ⟨_,ok⟩ := of_graph check
  have path := owner.2
  rw [same_graph ok] at path
  exact document_origin read path (Origins.original (documents read) ok owner.1 binding.local)

/-- Go-to-definition for a typed variable use points to a lexical
    binder in the document text that the editor validated, through
    projection expansion, import renaming and template substitution. -/
theorem source_definition (seen : Observed input out x) (msg : x.message = .request rid method params)
    (who : Requested x.server (toJson params) file pos) (picked : Selection file.index pos sym r)
    (graph : Returned (load d tab) u g t) (idx : Returned (surface d g provider tab) t file.index v)
    (tracked : (file.index.uses[picked.source.area.start]?).isSome) :
    ∃ prog fn, Returned (provider.admit g tab) t prog v ∧ owned prog fn ∧
      ∃ b : Bound d fn picked.source.area.start sym, b.original ∧
        Returned (State.answer out rid (toJson (d.atToken b.token))) x.received () x.sent := by
  obtain ⟨prog,fn,admit_,owner,b,sent⟩ := scalar_definition seen msg who picked idx tracked
  exact ⟨prog,fn,admit_,owner,b,direct_origin graph admit_ owner b,sent⟩

theorem Supplies.original (h : Supplies d tab s u v fn) (binding : Bound d fn pos sym) (direct : s.project = none) :
    binding.original := by
  cases h with
  | project project => rw [direct] at project; cases project
  | scalar loaded _ ok selected => exact direct_origin loaded ok selected binding

end Navigation

end ViveProofs.Diagnostics.Editor
