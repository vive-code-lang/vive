-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Views
import Vive.Compiler.Rendered.Views.Profile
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

abbrev byValue := Vive.Compiler.Rendered.Views.byValue

abbrev Emission (r : Request) (source : Checked) (root : String) (origin : Checked := source) (profile : Option Bool := none) :=
  Vive.Compiler.Rendered.Views.Emission r source root (Vive.Compiler.Rendered.Views.Profile.output profile (r.emit origin root))

def certify (r : Request) (source : Checked) (root : String) (origin : Checked := source) (profile : Option Bool := none) :
    Result (Emission r source root origin profile) :=
  Vive.Compiler.Rendered.Views.emission r source root (Vive.Compiler.Rendered.Views.Profile.output profile (r.emit origin root))

theorem Emission.admits (e : Emission r source root origin profile) (actual : Addresses) :
    Native.ViewC.preflight e.product actual = some true ↔
      ∃ rs, Native.ViewC.footprints e.original (byValue r) = some rs ∧ Admitted actual rs :=
  e.header.admits actual

theorem Emission.linked {header : String} (e : Emission r source root origin profile) (runtime : Vive.C.Views.Runtime.Checked clang header)
    (h : Vive.C.Scalar.Helpers) (actual : Addresses) :
    Runtime.preflight e.product clang header h actual = some true ↔
      ∃ rs, Native.ViewC.footprints e.original (byValue r) = some rs ∧ Admitted actual rs :=
  Runtime.admits e.header runtime h actual

end ViveProofs.Renderer.Views
