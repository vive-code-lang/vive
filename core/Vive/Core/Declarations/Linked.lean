-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core

/-- Record and procedure declarations after linking and specialization.
    Use these names when replaying the flow checker on a checked worker. -/
def Checked.declarations (p : Checked) : Program :=
  { records := p.records, procs := p.procs.map (·.decl) }

end Vive.Core
