-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Analysis

abbrev Links := Array (List Nat)

@[inline] def Links.neighbors (ps : Links) (i : Nat) := ps[i]?.getD []

/-- Reverse the dependency relation, preserving edge multiplicity. -/
@[inline] def Links.transpose (n : Nat) (reads : Nat → List Nat) : Links := Id.run do
  let mut graph := Array.replicate n []
  for i in [:n] do
    for j in reads i do graph := graph.modify j (i :: ·)
  return graph

end Vive.Analysis
