-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Surface.Frame.LocatedMessage

namespace Vive.Surface.CoreRejection
open Lean (Json toJson)

private def diagnostic (phase message : String) (site : List (String × Json)) : Json :=
  Json.mkObj ([("code",toJson "S_CORE_REJECTED"),("phase",toJson phase),("message",toJson message)] ++ site)

/-- A provider query identifies the dependency that supplied the rejected declarations. -/
def declarations (file : System.FilePath) (message : String) : Json :=
  diagnostic "core-declarations" message [("source",toJson file.toString)]

/-- Report only coordinates from the captured source files. A row or
    declaration address supplies a line but no token column. -/
def admission (files : List String) (message : String) : Json :=
  match Frame.LocatedMessage.inFiles files message with
  | none => diagnostic "core-admission" message []
  | some msg =>
    let col := match msg.address with
      | .token c => [("column",toJson c)]
      | .row | .declaration => []
    diagnostic "core-admission" msg.reason (("source",toJson msg.file) :: ("line",toJson msg.line) :: col)

/-- Recover a checked Core rejection from the I/O exception shared by command-line requests. -/
def read? (message : String) : Option Json := do
  let value ← (Json.parse message).toOption
  guard ((value.getObjValAs? String "code").toOption == some "S_CORE_REJECTED")
  return value

end Vive.Surface.CoreRejection
