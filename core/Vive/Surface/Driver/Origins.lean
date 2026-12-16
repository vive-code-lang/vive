-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Source.Signature.Types

namespace Vive.Surface.Driver

/-- For a frame with exact loans, add omitted lenders to the declared
    type spellings. Written choices and pairs stay intact. -/
def exactLoanFrame? (sig : Source.Signature) (args : List Core.Slot) : Option Source.Signature := do
  let roots := args.foldl (init := ({} : Std.HashMap String String)) fun names f =>
    f.exactRoot?.elim names (names.insert f.name)
  guard (!roots.isEmpty)
  let entry := sig.entry.map fun field => Id.run do
    let .slot f := field | return field
    let some root := roots[f.name]? | return field
    let some ty := f.type | return field
    if ty.contains '@' then return field
    return .slot {f with type := some (ty ++ "@" ++ root)}
  return {sig with entry}

end Vive.Surface.Driver
