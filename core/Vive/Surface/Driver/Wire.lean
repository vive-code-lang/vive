-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.InputArity
import Vive.Surface.Driver.CallJson
import Vive.Identifier.Qualified
import Vive.Surface.Token
import Vive.Surface.Operations.Diagnostics
import Vive.Surface.CoreRejection

namespace Vive.Surface.Driver
open Lean

abbrev Object := List (String × Json)

def json (fields : Object) : Json := Json.mkObj fields

def string? (obj : Json) (name : String) := (field? obj name).bind (·.getStr?.toOption)

def stringField (obj : Json) (name : String) : IO String := IO.ofExcept (obj.getObjValAs? String name)

def inputError (path : String) (site : Site) (message : String) : Except String α :=
  failAt path site "S_INPUT" message

def inputResult (path : String) (site : Site) : Except String α → Except String α
  | .ok value => .ok value
  | .error reason => inputError path site reason

/-- A file name can start with S_ or contain separators. A diagnostic code
    follows a complete token location and occupies a field of its own. -/
def diagnostic? (message : String) : Option Json :=
  let (message,details) := Operations.Diagnostics.separateDetails message
  let parts := message.splitOn ": "
  parts.zipIdx.findSome? fun (code,i) => do
    guard (code.startsWith "S_" && Identifier.valid code)
    let location := String.intercalate ": " (parts.take i)
    let (row,col) ← splitAtLast? location ':'
    let (file,line) := (splitAtLast? row ':').getD ("",row)
    let line ← line.toNat?
    let col ← col.toNat?
    let fields := [("code",toJson code),("line",toJson line),("column",toJson col),
      ("message",toJson (String.intercalate ": " (parts.drop (i+1))))]
    return json (fields ++ (details.toList.map fun d => ("details",d)) ++ (if file.isEmpty || file == "<source>" then [] else [("source",toJson file)]))

def toolError (message : String) : Json := json [("status","tool-error"),("message",message)]

def failure (e : IO.Error) : UInt32 × Json :=
  if let some d := CoreRejection.read? e.toString then (2,json [("status","rejected"),("diagnostic",d)])
  else if let some d := diagnostic? e.toString then (2,json [("status","rejected"),("diagnostic",d)])
  else (3,toolError e.toString)

end Vive.Surface.Driver
