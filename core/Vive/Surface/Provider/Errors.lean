-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Surface.Token

namespace Vive.Surface.Provider
open Lean (Json toJson)

/-- A standalone client can select the checked Core library that supplies its bindings. -/
def required (path : String) (site : Site) (reason : String) (code := "S_LIBRARY") : Except String α :=
  failAt path site code s!"{reason}. For a standalone client, pass --core-library FILE."

def rejection (file : System.FilePath) (message : String) : Json :=
  Json.mkObj [("code","S_CORE_REJECTED"),("source",toJson file.toString),
              ("phase","core-declarations"),("message",toJson message)]

/-- Recover a checked Core rejection from the I/O exception shared by command-line requests. -/
def rejection? (message : String) : Option Json := do
  let value ← (Json.parse message).toOption
  guard ((value.getObjValAs? String "code").toOption == some "S_CORE_REJECTED")
  return value

end Vive.Surface.Provider
