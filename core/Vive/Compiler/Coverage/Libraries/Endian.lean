-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.Endian.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

def endian? (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in Endian.Operation.all do
    for fmt in Endian.Format.all do
      let profile := (Endian.certify? p proc fmt q).map (fun c => (none,c.worker.cost)) <|>
        (Endian.sized? p proc fmt q).map (fun ⟨reply,c⟩ => (some reply,c.cost))
      if let some (reply,cost) := profile then
        let direction := if fmt = .big then "big-endian" else "little-endian"
        let meaning := match q with
          | .read => s!"Reads the leading field as an unsigned {direction} base-256 integer"
          | .write =>
            let prefix_ := s!"Writes the {direction} field and preserves the suffix and all other memory."
            match reply with
            | some .exits => prefix_ ++ " Refusal preserves all memory"
            | _ => prefix_ ++ " An oversized value returns Error(1) before writing"
        let handling := match reply,q with
          | none,_ => "Widths outside 1..8 fail without publishing a result. A short view returns Error(0) before checking the value"
          | some .tagged,_ => "Tag 0 carries the result. Tag 1 carries the error code. A short view yields Error(0) before checking the value"
          | some .exits,.read => "A short view refuses without publishing a result. Memory is unchanged"
          | some .exits,.write => "Success returns the width. A short view refuses with tag 0 before checking the value. Overflow refuses with tag 1"
        let domain := if reply.isSome then ["The input width is from 1 through 8"] else []
        return report "VC-001" (fmt.name ++ "." ++ q.name) cost.fixed
          ["Vive.Core.Reference.Library.Adapter.Implementation.executes","Vive.Core.Reference.Library.Endian.read_after_write",
           "Vive.Core.Reference.Library.Endian.write_after_read"]
          [meaning,handling]
          ("A stored byte view of length below 2^64, backed when nonempty, the input words and vacant result slots" :: domain)
  none

end Vive.Compiler.Coverage.Libraries
