-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating.Hosted.Export
import ViveProofs.Exports.Floating.Hosted.Call
import ViveProofs.Exports.Floating.Source

/-!
# From the selected source graph to its public numerical call

The wrapper belongs to the ordinary emitted C product. Its call
matches the typed source worker under the shared numerical and word
provider environment, including the preflight, every handler, the
ordered call stack and the public result object. If the worker uses
only raw IEEE transfers between services, the ordinary arithmetic
condition on the platform follows from the image.
-/

namespace ViveProofs.Exports.Floating.Hosted

open Vive.Core Reference
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.RenderedFloating.Hosted (IssuedExport)
open Renderer.Floating.Hosted (Environment Compatible)

structure File (files : Vive.Source.Files) (root : String) (req : Request) where
  translation : Surface.Translation files root
  artifact : IssuedExport translation.selected.graph root (req.emit translation.input root)

def certifyFile (files : Vive.Source.Files) (root : String) (req : Request) : Result (File files root req) := do
  let tr ← Surface.certify files root
  return ⟨tr,← Vive.Compiler.RenderedFloating.Hosted.issue tr.input tr.selected.graph root req⟩

def SourceResult (p : Checked) (name : String) (arity : Nat) (policy : RunPolicy) (env : Environment p σ) (m : Memory)
    (xs : List Datum) (dst : Nat) (caller : Vive.C.Scalar.Store) (allow : Bool) (state : σ) (out : Vive.C.Scalar.Status) (final : σ) :=
  ∃ q, p.findProc? name = some q ∧ Expected p q arity policy env m xs dst caller allow state out final

def Emitted (output : Result Vive.C.Export) (text : String) (ctrl : Bool) (env : Environment p σ)
    (platform : Vive.C.Floating.Platform) (xs : List Datum) (dst : Nat) (caller : Vive.C.Scalar.Store)
    (state : σ) (out : Vive.C.Scalar.Status) (final : σ) :=
  ∃ prod, output = .ok prod ∧ text ∈ prod.unit.definitions ∧
    ∃ adapter, Vive.C.Floating.Parser.parseAdapter text = some adapter ∧
      Vive.C.Floating.Hosted.publicCall prod.unit.definitions text ctrl platform env.toServices (actuals adapter.call.inputs xs) dst caller state out final

theorem issued_iff (cert : IssuedExport graph name output) (legal : Legal cert.call xs) (ready : Ready cert.call dst caller)
    (model : Compatible cert.call.image platform) {env : Environment graph σ} :
    Emitted output cert.call.text ctrl env platform xs dst caller state out final ↔
      SourceResult graph name cert.call.arity policy env mem xs dst caller (cert.call.adapter.permits ctrl) state out final := by
  unfold Emitted SourceResult
  simp only [cert.emitted,cert.call.parsed,cert.call.image.selected,Except.ok.injEq,Option.some.injEq,exists_eq_left',cert.call.member,true_and]
  exact public_iff legal ready model

variable (c : File files name req)

theorem source_iff (legal : Legal c.artifact.call xs) (ready : Ready c.artifact.call dst caller)
    (model : Compatible c.artifact.call.image platform) {env : Environment c.translation.selected.graph σ} :
    Emitted (req.emit c.translation.input name) c.artifact.call.text ctrl env platform xs dst caller state out final ↔
      SourceResult c.translation.selected.graph name c.artifact.call.arity policy env mem xs dst caller
        (c.artifact.call.adapter.permits ctrl) state out final :=
  issued_iff c.artifact legal ready model

theorem source_bits (legal : Legal c.artifact.call xs) (ready : Ready c.artifact.call dst caller)
    (pure : c.artifact.call.image.primitives = []) {env : Environment c.translation.selected.graph σ} :
    Emitted (req.emit c.translation.input name) c.artifact.call.text ctrl env platform xs dst caller state out final ↔
      SourceResult c.translation.selected.graph name c.artifact.call.arity policy env mem xs dst caller
        (c.artifact.call.adapter.permits ctrl) state out final :=
  source_iff c legal ready (Renderer.Floating.Group.Compatible.raw pure)

end ViveProofs.Exports.Floating.Hosted
