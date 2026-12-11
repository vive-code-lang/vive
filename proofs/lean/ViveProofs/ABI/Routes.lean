-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Request
import ViveProofs.ABI.Inputs

/-!
# Inline and shared Core exports (S-RECORD-008)

The two call strategies start at the same public declaration. The
reader admits the actual emitted Core text for each strategy and
certifies the argument checks in each resulting worker. The module
is self-contained when read through Compiler.fromSource.
-/

namespace ViveProofs.ABI.Routes
open Vive Surface Compiler.ValueABI

structure Request where
  name : String
  options : Surface.Program.LoadOptions := {}
  outputDir : Option System.FilePath := none
  coreName : Option String := none
  hostName : String := "vive_export"
  byValue : Bool := false

def Request.host (r : Request) (name : String) : Inputs.Request :=
  { name, symbol := r.hostName, byValue := r.byValue }

structure Origin (p : Surface.Program) (r : Request) where
  fn : CheckedFunction
  publicEntry : (Driver.interface p r.options).hostEntry r.name = .ok fn
  unit : Export.Input
  exported : p.exportInput fn.decl.name.text r.outputDir = .ok unit

def origin (p : Surface.Program) (r : Request) : Except String (Origin p r) := do
  let ⟨fn, member⟩ ← Vive.Core.Result.attach ((Driver.interface p r.options).hostEntry r.name)
  let ⟨unit, built⟩ ← Vive.Core.Result.attach (p.exportInput fn.decl.name.text r.outputDir)
  return ⟨fn,member,unit,built⟩

structure Route {p : Surface.Program} {r : Request} (src : Origin p r) (mode : CallPlan.Mode) where
  product : Export.Product
  emitted : Export.produce src.unit mode r.coreName = .ok product
  core : Core.Checked
  admitted : Compiler.fromSource product.text = .ok core
  result : Inputs.Prepared p.checked.types src.fn core (r.host product.entry)

def certify (src : Origin p r) (mode : CallPlan.Mode) : Except String (Route src mode) := do
  let ⟨product, emitted⟩ ← Vive.Core.Result.attach (Export.produce src.unit mode r.coreName)
  let ⟨core, admitted⟩ ← Vive.Core.Result.attach (Compiler.fromSource product.text)
  return ⟨product,emitted,core,admitted,
    ← Inputs.prepare p.checked.types src.fn core (r.host product.entry)⟩

/-- The emitted declarations keep the source site when a shared
helper receives a unit-local spelling. A match proposes its declared
shape to the independent contract checker. -/
def Route.hints {src : Origin p r} (c : Route src mode) : Results.Hints := fun name => do
  let some d := c.product.declarations.find? (fun d => d.procedure.any (·.name == name))
    | throw "missing emitted declaration"
  let some f := p.checked.functions.find? (fun f =>
    d.header.file == some f.path && d.header.number == f.decl.name.line && d.header.column == f.decl.name.column)
    | throw "missing retained declaration site"
  return Results.Schema.ofSignature (← signature p.checked.types f)

def Route.results {src : Origin p r} (c : Route src mode) :=
  Results.read c.result.graph c.product.entry c.result.layout c.hints

structure Both (p : Surface.Program) (r : Request) where
  source : Origin p r
  inlineRoute : Route source .inline
  sharedRoute : Route source .shared

def both (p : Surface.Program) (r : Request) : Except String (Both p r) := do
  let src ← origin p r
  return ⟨src, ← certify src .inline, ← certify src .shared⟩

/-- The input and result layouts of any two routes, including the
resolved widths and nominal declarations, coincide. -/
theorem Route.sameLayout (a : Route s m) (b : Route s n) : a.result.layout = b.result.layout :=
  Except.ok.inj (a.result.described.symm.trans b.result.described)

/-- The lowered workers use the same sequence of value tests for all
inputs. The continuation positions are independent of each other. -/
theorem Route.inspects (a : Route s m) (b : Route s n) (w : Words) :
    Inspects a.result.layout w a.result.worker a.result.validation.lowered.continuation.pc ∧
    Inspects a.result.layout w b.result.worker b.result.validation.lowered.continuation.pc := by
  refine ⟨a.result.validation.lowered.inspects w, ?_⟩
  rw [a.sameLayout b]
  exact b.result.validation.lowered.inspects w

end ViveProofs.ABI.Routes
