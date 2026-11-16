-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json

namespace Vive.Surface.Provider
open Lean (Json toJson)

def rejection (file : System.FilePath) (message : String) : Json :=
  Json.mkObj [("code","S_CORE_REJECTED"),("source",toJson file.toString),
              ("phase","core-declarations"),("message",toJson message)]

/-- Recover a checked Core rejection from the I/O exception shared by command-line requests. -/
def rejection? (message : String) : Option Json := do
  let value ← (Json.parse message).toOption
  guard ((value.getObjValAs? String "code").toOption == some "S_CORE_REJECTED")
  return value

end Vive.Surface.Provider
