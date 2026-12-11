-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeLabel
import Vive.Core.Keys.Kind

namespace Vive.Core.KeyLower

/-- The shortest underscore extension outside the entry's namespace. -/
@[irreducible] def freshPrefix (entry : String) : String :=
  let stem := "__vive_"
  if entry.startsWith stem then
    let suffix := entry.toList.drop stem.length
    stem ++ String.mk ('_' :: suffix.takeWhile (· == '_'))
  else stem

/-- An independent link of a caller reaches only a subset of the key types.
    Give the same operation on the same type the same name in either image. -/
def keySymbol (entry : String) : Keys.Kind → Ty → String :=
  let stem := freshPrefix entry
  fun kind t => stem ++ "key_" ++ Identifier.sequence [kind.name, Naming.typeLabel t]

def helperSymbol (entry : String) : String → String :=
  let stem := freshPrefix entry ++ "lib_"
  fun n => stem ++ n

end Vive.Core.KeyLower
