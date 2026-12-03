-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Hosted
import ViveProofs.Renderer.Target.Workers

/-! Public call guarantees under the active compiler macros. The
    authorized export is the original product. The interpretation
    selects its emitted conditional bodies with the preprocessor. -/
namespace ViveProofs.Exports.Target
open Vive.Core Reference
open Vive.C.Scalar
open Vive.C.Scalar.Preprocessor
open Vive.Compiler.Rendered.Target (output)
open Vive.C.Scalar.Foreign (Service responses)
open Native.ScalarC.Hosted (Supplies catalog)

def product (macros : Macros) (original : Result Vive.C.Export) : Option Vive.C.Export := do
  let raw ← original.toOption
  return {raw with unit := ← active macros raw.unit}

theorem issued (flags : speed macros = fast) (made : output fast action = .ok chosen) :
    ∃ raw, action = .ok raw ∧ active macros raw.unit = some chosen.unit ∧
      chosen = {raw with unit := chosen.unit} := by
  obtain ⟨raw,hit,h⟩ := Result.bind_ok made
  cases pick : specialize fast raw.unit with
  | none => simp [pick] at h
  | some u =>
    simp [pick] at h
    cases h
    exact ⟨raw,hit,Renderer.Target.active_unit flags pick,rfl⟩

theorem produced (flags : speed macros = fast) (made : output fast action = .ok chosen) :
    product macros action = some chosen := by
  obtain ⟨raw,hit,picked,eq⟩ := issued flags made
  simp [product,hit,Except.toOption,picked,←eq]

def call (macros : Macros) (action : Result Vive.C.Export) (wrapper worker : String)
    (xs : List Int) (dst : Nat) (caller : Store) (n : Nat) : Status :=
  match product macros action with
  | none => .undefined
  | some chosen => Shared.runExport wrapper worker xs dst caller n chosen.unit.definitions Parser.parsePhysical

def serviceCall (macros : Macros) (action : Result Vive.C.Export) (provider : Service σ)
    (xs : List Int) (dst : Nat) (caller : Store) (n : Nat) (state : σ) : Status × σ :=
  match product macros action with
  | none => (.undefined,state)
  | some chosen => Renderer.Control.physicalExport chosen provider xs dst caller n state

variable {s : Surface.Selected input src registry root} {r : Request}

theorem authorized (c : Artifact s.graph root (output fast (r.emit input root)) family) (flags : speed macros = fast) :
    c.call.adapter.name = r.symbol ∧ Authorized s.graph r.options.trusted := by
  obtain ⟨_,emitted,_,eq⟩ := issued flags c.emitted
  obtain ⟨_,sent⟩ := Exports.selected (s := s) emitted
  exact ⟨c.call.named.trans ((congrArg Vive.C.Export.symbol eq).trans sent.symbol),sent.allowed⟩

abbrev Closed (s : Surface.Selected input src registry root) (r : Request) (fast : Bool) :=
  Artifact s.graph root (output fast (r.emit input root))

def certify (s : Surface.Selected input src registry root) (r : Request) (fast : Bool) : Result (Closed s r fast) :=
  Vive.Compiler.Rendered.Target.publicCall fast input s.graph root r

theorem source_iff (c : Closed s r fast) (flags : speed macros = fast) (bound : Carriers c.call.inputs xs)
    (good : valid c.call.inputs xs) (dstReady : Writable c.call.adapter.result dst caller) :
    (∃ n out, call macros (r.emit input root) c.call.text c.call.image.definition.text xs dst caller n = .returned ok out ∧
      hostResult dst ok out = bits) ↔
      Answer s.whole.meaning root policy (Exports.arguments c.call.inputs xs) m c.call.inputs.length ok bits := by
  simp only [call,produced flags c.emitted,Renderer.Shared.export_eq]
  simpa only [Answer,AnswerWith,Specification.completed_iff s.whole,(Artifact.physical c).returns] using
    c.selected_iff bound good dstReady

abbrev Open (s : Surface.Selected input src registry root) (r : Request) (fast : Bool) :=
  Hosted.Artifact s.graph root (output fast (r.emit input root))

def certifyHosted (s : Surface.Selected input src registry root) (r : Request) (fast : Bool) : Result (Open s r fast) :=
  Vive.Compiler.Rendered.Target.hostedCall fast input s.graph root r

theorem hosted_iff (c : Open s r fast) (flags : speed macros = fast) (host : Supplies (catalog s.graph) (responses service))
    (bound : Carriers c.call.inputs xs) (good : valid c.call.inputs xs) (dstReady : Writable c.call.adapter.result dst caller) :
    (∃ n out, serviceCall macros (r.emit input root) service xs dst caller n start = (.returned ok out,final) ∧
      hostResult dst ok out = bits) ↔
      AnswerWith (Hosted.serviceOracle s.graph service) start final s.whole.meaning root policy
        (Exports.arguments c.call.inputs xs) m c.call.inputs.length ok bits := by
  simp only [serviceCall,produced flags c.emitted]
  simpa only [Hosted.Returns, Hosted.isolated, Renderer.Control.export_iff, AnswerWith, Specification.completed_iff s.whole]
    using Hosted.selected_iff c host bound good dstReady

end ViveProofs.Exports.Target
