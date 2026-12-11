-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Token

namespace Vive.Surface.Provider

/-- A standalone client can select the checked Core library that supplies its bindings. -/
def required (path : String) (site : Site) (reason : String) (code := "S_LIBRARY") : Except String α :=
  failAt path site code s!"{reason}. For a standalone client, pass --core-library FILE."

end Vive.Surface.Provider
