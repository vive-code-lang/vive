-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.EarlySuccess
import ViveProofs.Optimization.Elision
import ViveProofs.Optimization.Graph
import Vive.Compiler.Optimization.Banks
import Vive.Compiler.Optimization.Scheduled
import ViveProofs.Optimization.Pipeline
import ViveProofs.Optimization.Service
import Vive.Core.Native.Prepare
import ViveProofs.Specification.Refinement
import ViveProofs.Optimization.BitDemand
import ViveProofs.Optimization.PackedPredicate
import ViveProofs.Optimization.Naming.Availability.Projection
import ViveProofs.Optimization.Naming.Semantics
import ViveProofs.Optimization.Parameters.Roots
import ViveProofs.Optimization.WordFacts

/-!
# VC-016 · The graph used for native lowering

`prepareExact` runs the default lowering preparation for a concrete
entry. It checks the actual result against the selected input graph.
`Prepared.source_iff` continues the source correspondence through this
stage for programs whose primitive actions align. The execution here
uses the serial Reference semantics for both graphs.
-/

namespace ViveProofs.Optimization
open Vive.Core Vive.Compiler.Optimization Specification

/-- Retain the exact graph prepared for an ordinary native export. -/
structure Prepared (p : Checked) (name : String) where
  lowering : Native.Lowering
  issued : Native.Lowering.prepare p name "" false (boundary := .host) = .ok lowering
  matched : Exact p lowering.graph name

def prepareExact (p : Checked) (name : String) : Result (Prepared p name) := do
  match ran : Native.Lowering.prepare p name "" false (boundary := .host) with
  | .error e => throw e
  | .ok l => return ⟨l, ran, ← align p l.graph name⟩

theorem Prepared.completed_iff (checked : Prepared graph root) :
    Completed graph root policy oracle args m s result n t ↔
      Completed checked.lowering.graph root policy oracle args m s result n t := by
  obtain ⟨a, b, left, right, _⟩ := checked.matched.forward.lookup root checked.matched.forward.rootMem
  simp only [Completed, left, right, Option.some.injEq, exists_and_left]
  simpa using (checked.matched.run left right (policy := policy) (oracle := oracle)
    (args := args) (m := m) (s := s) (n := n) (t := t) (v := result))

/-- The expanded source permits exactly the completed outcomes of the
    prepared graph, with the same provider, return frame and final memory. -/
theorem Prepared.source_iff {s : Surface.Selected input src catalog root}
    (checked : Prepared s.graph root) :
    Completed s.whole.meaning root policy oracle args m initial result n final ↔
      Completed checked.lowering.graph root policy oracle args m initial result n final :=
  (Specification.completed_iff s.whole).trans checked.completed_iff

end ViveProofs.Optimization
