-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Core.IR.Program

namespace Vive.Core.Optimizer

/-- Worker numbers are positions in the current graph. -/
def workerIds (graph : Checked) : Std.HashMap String Nat :=
  Analysis.Indexed.positions graph.procs (·.decl.name)

/-- Facts shared by every worker in the reachable graph. -/
structure CallPlan where
  graph : Checked
  saved : Std.HashMap String (List Nat)
  silent : Std.HashMap String Bool

end Vive.Core.Optimizer

namespace Vive.Core.ContextCalls

abbrev Arguments := List (Nat × UInt64)

structure Choice where
  source : String
  arguments : Arguments
  sites : Nat
  originalWork : Nat
  residualWork : Nat
  deriving Inhabited, Repr

structure Plan where
  graph : Checked
  choices : Std.HashMap String Choice := {}

end Vive.Core.ContextCalls
