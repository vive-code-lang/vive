-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

/-! Direct call candidates shared by the library protocol readers. The
    selected procedure carries both its source name and its foreign binding. -/
namespace Vive.Core.Reference.Library.Dialogue

abbrev Callees := List CheckedProc

/-- Keep resolved direct calls in instruction order, including duplicates. -/
def callees (p : Checked) (q : CheckedProc) : Callees :=
  q.code.foldr (fun ins calls => match ins with
    | .step (.call name ..) .. =>
      match p.findProc? name with
      | some callee => callee :: calls
      | none => calls
    | _ => calls) []

def Callees.foreign (calls : Callees) (symbol : String) : Bool :=
  calls.any (·.decl.foreignSymbol == some symbol)

end Vive.Core.Reference.Library.Dialogue
