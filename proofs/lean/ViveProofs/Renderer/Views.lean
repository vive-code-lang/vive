-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Export
import Vive.Core.Native.ViewC.Public

/-! # Public C byte-view preflight

    Run the production exporter with the requested symbol, result mode,
    optimizer and placement. Read its complete public function. The
    signature binds each pointer/size pair to its worker descriptor and
    checks the result arguments and publication in declaration order.
    For a flat 64-bit address space and the specified range helpers,
    `Emission.admits` identifies every accepted combination of input
    and result addresses. A writable byte belongs to a single declared
    range. Read-only views can overlap, and empty views can be null.

    The theorem concerns preflight. Executing a worker requires the
    caller's objects to be alive and backed by their declared storage. -/
namespace ViveProofs.Renderer.Views
open Vive.Core Vive.Compiler.Rendered
open Vive.C.Views

abbrev byValue (r : Request) := r.options.valueRoots.contains r.symbol

structure Emission (r : Request) (source : Checked) (root : String) where
  product : Vive.C.Export
  generated : r.emit source root = .ok product
  original : CheckedProc
  selected : source.findProc? root = some original
  header : Native.ViewC.Public original r.symbol (byValue r) product

def certify (r : Request) (source : Checked) (root : String) : Result (Emission r source root) := do
  match selected : source.findProc? root with
  | none => throw "missing public declaration"
  | some q =>
    match made : r.emit source root with
    | .error why => throw why
    | .ok product => return ⟨product,made,q,selected,← Native.ViewC.inspect q r.symbol (byValue r) product⟩

theorem Emission.admits (e : Emission r source root) (actual : Addresses) :
    Native.ViewC.preflight e.product actual = some true ↔
      ∃ rs, Native.ViewC.footprints e.original (byValue r) = some rs ∧ Admitted actual rs :=
  e.header.admits actual

end ViveProofs.Renderer.Views
