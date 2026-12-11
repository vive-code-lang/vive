-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Document
import ViveProofs.Inference.Origins.Mixed.Original

/-! The authored binder of a checked variable in an editor buffer, including mixed frame graphs. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Vive.Surface (ModuleGraph Frontend CheckedFunction)
open Inference.Origins (Local Edge)

theorem companions (load_ : Returned (ModuleGraph.load path original tab standalone saved) u graph v) :
    Inference.Origins.Mixed.Companions graph := by
  obtain ⟨h⟩ := Lexical.loaded load_
  exact fun _ mem => ViveProofs.Parser.Modules.readGraphUnit_iff.mp (h.closure.parsed _ mem)

/-- The imported frame signatures used to check a mixed unit cannot
    displace a lexical declaration in the client document. -/
theorem mixed_origin (read : Returned (load d tab) u g v) (source : Vive.Source.frameGraph g provider = .ok (path,frame,some front))
    (owner : owned (program front) fn) (binding : Bound d fn pos sym) : binding.original := by
  obtain ⟨h⟩ := Lexical.loaded read
  obtain ⟨_,hit,_⟩ := h.first
  have ok := mixed_admitted source
  have name : fn.path = front.graph.modules[0]!.label := owner.2
  rw [same_graph ok,Inference.Origins.Mixed.first g (Array.getElem?_eq_some_iff.mp hit).1] at name
  exact document_origin read name (Inference.Origins.Mixed.original (documents read) (companions read) ok owner.1 binding.local)

theorem Supplies.original (h : Supplies d tab s u v fn) (binding : Bound d fn pos sym) (direct : s.project = none) :
    binding.original := by
  cases h with
  | project project => rw [direct] at project;cases project
  | scalar loaded _ ok selected => exact direct_origin loaded ok selected binding
  | mixed loaded _ source selected => exact mixed_origin loaded source selected binding

end Navigation

end ViveProofs.Diagnostics.Editor
