-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.Identifier

namespace Vive.Core.Native.HostABI

private def stem := "vive_"

/-- The frame runtime's names are independent of the roots in a link. -/
def runtimeSymbol (name : String) : Bool :=
  name == "main" || name.startsWith "vv_rt_"

def checkSymbol (symbol : String) : Result Unit := do
  unless symbol.startsWith stem && symbol != stem && Identifier.valid symbol do
    throw "export symbol must be an ASCII C identifier starting with 'vive_'"

end Vive.Core.Native.HostABI
