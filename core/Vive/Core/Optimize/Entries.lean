-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core

/-- Workers that can be invoked without a direct call in the graph.
    Their inputs and observed outputs cannot be inferred from those calls alone. -/
def Checked.openEntries (graph : Checked) (root : String) : List String :=
  root :: (graph.residentEdits.map (·.2.target) ++ graph.procs.filterMap fun p => p.decl.callback.map (·.1))

end Vive.Core
