-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Source.Signature.Types

namespace Vive.Surface.Driver

/-- Keep the declared type spelling and make its inferred exact lender
    explicit. Written origins, including choices and pairs, stay intact. -/
def inferredLoanTypes (sig : Source.Signature) (args : List Core.Slot) : List (Source.Formal × String) :=
  let roots := Std.HashMap.ofList (args.filterMap fun f => f.exactRoot?.map (f.name,·))
  if roots.isEmpty then [] else sig.formals.filterMap fun f => do
    let root ← roots[f.name]?
    let ty ← f.type
    guard (!ty.contains '@')
    return (f,ty ++ "@" ++ root)

end Vive.Surface.Driver
