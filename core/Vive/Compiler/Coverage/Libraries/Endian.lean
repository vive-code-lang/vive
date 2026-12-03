-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.Endian.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

def endian? (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in Endian.Operation.all do
    for fmt in Endian.Format.all do
      if let some c := Endian.certify? p proc fmt q then
        let direction := if fmt = .big then "big-endian" else "little-endian"
        let meaning := match q with
          | .read => s!"Reads the leading field as an unsigned {direction} base-256 integer"
          | .write => s!"Writes the {direction} field and preserves the suffix and all other memory. An oversized value returns Error(1) before writing"
        return report "VC-001" (fmt.name ++ "." ++ q.name) c.worker.cost.fixed
          ["Vive.Core.Reference.Library.Adapter.Implementation.executes","Vive.Core.Reference.Library.Endian.read_after_write",
           "Vive.Core.Reference.Library.Endian.write_after_read"]
          [meaning,"Widths outside 1..8 fail without publishing a result. A short view returns Error(0) before checking the value"]
          ["An empty or backed byte view of length below 2^64, the input words and vacant result slots"]
  none

end Vive.Compiler.Coverage.Libraries
