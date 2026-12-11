-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Calls
import ViveProofs.Optimization.BitDemand.Lowering

/-! # Shortening a field read

The original layout determines whether the access succeeds. The
compiler can load fewer bytes when later instructions use only some
bits of the word. `Issued.load` identifies the exact displacement,
width and shift from each selected native frame. `Issued.slice` does
the same for octet slices with initialized backing.

`Vive.Core.BitDemand.Flow.audit` reconstructs the demands on
mutable slots and checks the footprints selected by `BitDemand.program`.
Both callee exits account for all restored arguments. A successful
audit justifies the masks at every visit, including recursive calls.
`operands_sound` covers the actual cached binary transfer under
supplied known-bit and range facts. The raw audit uses literal facts
and treats other operand values as unknown.

`runs` preserves diagnostics, faults and the observable formals
through each instruction budget. `compiled` gives the equality
of the public observations and complete memory for an audited plan.
`inspect?` and `Issued.public` apply it to a prepared native lowering.
These statements concern the selected field payloads. Separate
certificates check the branch decisions made by other optimizations. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference Vive.Core.BitDemand.Flow

theorem compiled (ok : (audit p root (selected (Vive.Core.BitDemand.program p root formals))).isSome)
    (entry : p.procs.find? (·.decl.name == root) = some q) :
    (Machine.exec p run fuel (Machine.frame q args) [] m).map (publication q) =
      (exec (selected (Vive.Core.BitDemand.program p root formals)) p run fuel (Machine.frame q args) [] m).map
        (publication q) := by
  obtain ⟨cert,_⟩ := Option.isSome_iff_exists.mp ok
  exact public_eq cert entry run args m fuel

end ViveProofs.Optimization.BitDemand
