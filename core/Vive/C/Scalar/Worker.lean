-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Body
import Vive.C.Scalar.Worker.Parser

/-! Read and run a complete scalar C worker. -/
namespace Vive.C.Scalar

def runWorker (text : String) (addr : Address) (fuel : Nat) (store : Store) (helpers : Helpers := .specified)
    (read := Parser.parseWorker) : Status :=
  match read text with
  | some w => w.run addr fuel ⟨w.entry,store⟩ helpers
  | none => .undefined

end Vive.C.Scalar
