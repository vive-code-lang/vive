-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core

/-- All independent ABI entries of the selected native unit, in declaration order. -/
def Checked.unitEntries (graph : Checked) (root : String) : List String :=
  root :: graph.coEntries

structure EntryIndex where
  contains : String → Bool

/-- Build the predicate once before walking workers or their instructions. -/
def Checked.entryIndex (graph : Checked) (root : String) : EntryIndex :=
  if graph.coEntries.isEmpty then ⟨(· == root)⟩
  else ⟨(Std.HashSet.ofList (graph.unitEntries root)).contains⟩

/-- Workers that can be invoked without a direct call in the graph.
    Their inputs and observed outputs cannot be inferred from those calls alone. -/
def Checked.openEntries (graph : Checked) (root : String) : List String :=
  graph.unitEntries root ++ graph.residentEdits.map (·.2.target) ++ graph.procs.filterMap fun p => p.decl.callback.map (·.1)

end Vive.Core
