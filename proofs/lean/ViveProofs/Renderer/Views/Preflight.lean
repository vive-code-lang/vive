-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Export
import ViveProofs.Renderer.Views.Runtime

/-! # Public C byte-view preflight

    Run the production exporter with the requested symbol, result mode,
    optimizer and placement. Read its complete public function. The
    signature binds each pointer/size pair to its worker descriptor and
    checks the result arguments and publication in declaration order.
    For a flat 64-bit address space, `Emission.linked` identifies
    every accepted combination of input and result addresses using
    the four helper bodies parsed from the supplied runtime header.
    The proof includes clang's aligned-pointer shortcut for any
    constant-detection hint. `Emission.admits` is the same property
    expressed through the helper equations. A writable byte belongs to a single declared
    range. Read-only views can overlap, and empty views can be null.

    The theorem concerns preflight. Executing a worker requires the
    caller's objects to be alive and backed by their declared storage. -/
namespace ViveProofs.Renderer.Views
open Vive.Core Vive.Compiler.Rendered
open Vive.C.Views

abbrev byValue (r : Request) := r.options.valueRoots.contains r.symbol

structure Emission (r : Request) (source : Checked) (root : String) (origin : Checked := source) where
  product : Vive.C.Export
  generated : r.emit origin root = .ok product
  original : CheckedProc
  selected : source.findProc? root = some original
  header : Native.ViewC.Public original r.symbol (byValue r) product

def certify (r : Request) (source : Checked) (root : String) (origin : Checked := source) : Result (Emission r source root origin) := do
  match selected : source.findProc? root with
  | none => throw "missing public declaration"
  | some q =>
    match made : r.emit origin root with
    | .error why => throw why
    | .ok product => return ⟨product,made,q,selected,← Native.ViewC.inspect q r.symbol (byValue r) product⟩

theorem Emission.admits (e : Emission r source root origin) (actual : Addresses) :
    Native.ViewC.preflight e.product actual = some true ↔
      ∃ rs, Native.ViewC.footprints e.original (byValue r) = some rs ∧ Admitted actual rs :=
  e.header.admits actual

theorem Emission.linked {header : String} (e : Emission r source root origin) (runtime : Vive.C.Views.Runtime.Checked clang header)
    (h : Vive.C.Scalar.Helpers) (actual : Addresses) :
    Runtime.preflight e.product clang header h actual = some true ↔
      ∃ rs, Native.ViewC.footprints e.original (byValue r) = some rs ∧ Admitted actual rs :=
  Runtime.admits e.header runtime h actual

end ViveProofs.Renderer.Views
