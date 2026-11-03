-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import WordClock

/-- Reconstruct one checked SSA procedure from its coalesced frame before word optimization. -/
def main := WordClock.run fun q =>
  Vive.Core.CheckedProc.ofCode q.decl q.code q.unwind q.occupied q.graph.calls
