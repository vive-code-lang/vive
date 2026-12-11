-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Host.Owners
import Vive.Compiler.Rendered.Host.Optimization
import Vive.Core.Declarations.Linked
import Vive.Core.Reference.FrameOccupancy.Composition
import Vive.Core.Typing

/-! A typed host frame supplies the additional identity guarantee
for managed calls. The graph is the one captured by the host binder. -/
namespace Vive.Compiler.Rendered.Host.Owners

open Core

structure Accounts (graph : Checked) (root : String) : Prop where
  shape : products graph.records
  types : ∃ n, Typing.WellTyped graph root n
  frame : ∃ cert, Reference.FrameOccupancy.Composition.certify graph.declarations graph root = .ok cert

def accounts? (graph : Checked) (root : String) : Option (PLift (Accounts graph root)) := do
  if h : products graph.records then
    let ty ← (Typing.certify graph root).toOption
    match hit : Reference.FrameOccupancy.Composition.certify graph.declarations graph root with
    | .ok cert => return ⟨h,⟨ty.val,ty.property⟩,cert,hit⟩
    | .error _ => none
  else none

end Vive.Compiler.Rendered.Host.Owners
