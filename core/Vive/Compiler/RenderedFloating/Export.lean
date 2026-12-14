-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating
import Vive.Compiler.Correspondence.Conversion.Variation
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
comparison uses the exact reference bits. `stable` also recognizes
when source and optimized numerical formulas have the same
payload policy. Their complete sets of outcomes are determined
by the reference observations and this policy. This carries a
chosen quiet NaN through a transformation proved against the
deterministic reference.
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
  scalars : ¬original.decl.args.any Slot.hostEdit
  target : Checked
  path : Path source root target
  call : Public target root product
  parameters : SameParameters original.decl call.image.proc.decl

open Correspondence.Conversion (Classified Variation classified?)

structure Common (c : Artifact source root output) where
  kind : Variation
  sourceForm : Classified source c.original c.call.arity kind
  targetForm : Classified c.target c.call.image.proc c.call.arity kind

def Artifact.common? (c : Artifact source root output) : Option (Common c) := do
  let ⟨kind, original⟩ ← classified? source c.original c.call.arity
  let ⟨other, optimized⟩ ← classified? c.target c.call.image.proc c.call.arity
  if h : other = kind then return ⟨kind,original,h ▸ optimized⟩ else none

def Artifact.stable (a : Artifact source root output) :=
  a.path.isDirect || a.call.image.singleResult || a.common?.isSome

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
      return ⟨u, rfl, actual.image.proc, actual.image.selected, actual.signature.scalars, source, .direct, actual, rfl⟩
    let chain ← Rendered.composeWith source (← optimized.get) root wrapper.adapter.call.target u.unit (fun g _ => check g)
    if params : SameParameters chain.original.decl chain.image.image.proc.decl then
      let scalars ← Native.ScalarC.valueInputs chain.original.decl
      return ⟨u, rfl, chain.original, chain.selected, scalars.down, chain.target.graph, .optimized chain.optimization, chain.image, params⟩
    throw "optimized public floating signature differs from selected inputs"

abbrev Call (input source : Checked) (root : String) (request : Request) := Artifact source root (request.emit input root)

def readExport (input source : Checked) (root : String) (request : Request) : Result (Call input source root request) :=
  read source root (request.emit input root) (Thunk.mk fun _ => do return (← request.prepare source root).lowering.graph)

end Vive.Compiler.RenderedFloating.Export
