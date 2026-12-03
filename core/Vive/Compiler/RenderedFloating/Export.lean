-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating
import Vive.Compiler.Rendered.Export
import Vive.Core.Native.FloatingC.Export

/-!
# Inspecting a mixed public export of a selected graph

The image belongs to the exact product returned by the ordinary
export request. A direct match establishes all mixed control
labels against the selected graph itself. The alternative path
reconstructs and validates the optimizer's transformed graph
and checks agreement of the parameter types and entry modes.

On a direct path the worker result can use any allowed quiet
NaN. Through a deterministic optimizer certificate the original
comparison uses the exact reference bits. `stable` recognizes
when the word and floating primitives in that path have unique
results, so the same proof applies to every conforming host.
-/

namespace Vive.Compiler.RenderedFloating.Export

open Core
open Native.FloatingC.Export (Public)
open Rendered (Request Path)

structure Artifact (source : Checked) (root : String) (output : Result C.Export) where
  product : C.Export
  emitted : output = .ok product
  original : CheckedProc
  found : source.findProc? root = some original
  target : Checked
  path : Path source root target
  call : Public target root product
  parameters : SameParameters original.decl call.image.proc.decl

def Artifact.stable (a : Artifact source root output) := a.path.isDirect || a.call.image.worker.singleResult

def read (source : Checked) (root : String) (output : Result C.Export) (optimized : Thunk (Result Checked)) :
    Result (Artifact source root output) := do
  match output with
  | .error why => throw why
  | .ok u =>
    let some wrapper := Native.FloatingC.Export.locate? u | throw "missing mixed scalar public definition"
    let check : (graph : Checked) → Result (Public graph root u) := fun graph => do
      let image ← Native.FloatingC.Export.instanceOf wrapper graph root
      wrapper.attach image
    if let .ok actual := check source then
      return ⟨u, rfl, actual.image.proc, actual.image.selected, source, .direct, actual, rfl⟩
    let chain ← Rendered.composeWith source (← optimized.get) root wrapper.adapter.call.target u.unit (fun g _ => check g)
    if params : SameParameters chain.original.decl chain.image.image.proc.decl then
      return ⟨u, rfl, chain.original, chain.selected, chain.target.graph, .optimized chain.optimization, chain.image, params⟩
    throw "optimized public floating signature differs from selected inputs"

abbrev Call (input source : Checked) (root : String) (request : Request) := Artifact source root (request.emit input root)

def readExport (input source : Checked) (root : String) (request : Request) : Result (Call input source root request) :=
  read source root (request.emit input root) (Thunk.mk fun _ => do return (← request.prepare source root).lowering.graph)

end Vive.Compiler.RenderedFloating.Export
