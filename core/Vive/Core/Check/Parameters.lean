-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeConstructors
import Vive.Core.Result
import Vive.Identifier

namespace Vive.Core.Check

def checkParams (params : List String) : Result Unit := do
  Identifier.distinct "type parameter" params
  for name in params do
    if reservedTypeName name then throw s!"reserved type parameter '{name}'"

end Vive.Core.Check
