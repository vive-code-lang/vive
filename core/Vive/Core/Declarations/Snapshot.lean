-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Checked
import Vive.Frontend

namespace Vive.Core.Declarations

/-- Project the host-visible declarations of the linked source. -/
def ofFiles (input : Vive.Source.Files) (callerOrigin : Option String := none) : Result Interface := do
  let parsed ← Vive.Frontend.fromFiles input
  return { (← ofProgram parsed.program callerOrigin) with byteLayouts := parsed.byteLayouts }

/-- Project supplied module texts without reading the filesystem. -/
def ofSource (sources : Vive.Source.Texts) (callerOrigin : Option String := none) : Result Interface :=
  ofFiles {texts := sources} callerOrigin

end Vive.Core.Declarations
