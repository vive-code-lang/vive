-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Core.DebugInfo
import Vive.Core.IR.FieldIdentity
import Vive.Identifier
import Vive.Surface.Frame.LocatedMessage

namespace Vive.Surface.CoreRejection
open Lean (Json toJson)

structure Related where
  source : String
  line : Nat
  message : String
  deriving Lean.ToJson, Lean.FromJson

/-- The note separator comes after the complete path and row. -/
def related? (text : String) : Option Related := do
  let message :: parts := (text.splitOn ": note: ").reverse | none
  let (source,line) ← Core.sourceLine? (": note: ".intercalate parts.reverse)
  guard (!source.isEmpty)
  return {source,line,message}

open Core.IR.FrameOrigin in
def frameContext (notes : List Related) : List (String × Json) :=
  [("rule",toJson rule),("category",toJson category),("related",toJson notes)]

open Core.IR.FrameOrigin in
def fields (kind reason : String) : List (String × Json) := Id.run do
  let main := ("code",toJson kind)
  if kind != code then return [main,("message",toJson reason)]
  let lines := reason.splitOn "\n  "
  let notes := lines.tail.filterMap related?
  let body := if notes.length == lines.tail.length then lines.headD reason else reason
  let text := if body.startsWith heading then body.drop heading.length else body
  return main :: ("message",toJson text) :: frameContext notes

/-- Core can forward an already classified rejection at a row, without
    claiming that a particular token on that row caused the problem. -/
def typed? (reason : String) : Option (String × String) := do
  guard (reason.startsWith "S_")
  let kind :: _ :: _ := reason.splitOn ": " | none
  guard (Identifier.valid kind)
  return (kind,reason.drop (kind.length + 2))

private def diagnostic (phase message : String) (site : List (String × Json)) : Json :=
  let (kind,reason) := (typed? message).getD ("S_CORE_REJECTED",message)
  Json.mkObj (fields kind reason ++ ("phase",toJson phase) :: site)

/-- Report only coordinates from the captured source files. A row
    supplies a line without a token column. -/
private def located (phase : String) (msg : Frame.LocatedMessage.Diagnostic) : Json :=
  let col := match msg.address with
    | .token c => [("column",toJson c)]
    | .row => []
  diagnostic phase msg.reason (("source",toJson msg.file) :: ("line",toJson msg.line) :: col)

/-- A provider query identifies the dependency that supplied the rejected declarations. -/
def declarations (file : System.FilePath) (message : String) : Json :=
  match Frame.LocatedMessage.forFile message file.toString with
  | some msg => located "core-declarations" msg
  | none => diagnostic "core-declarations" message [("source",toJson file.toString)]

def admission (files : List String) (message : String) : Json :=
  match Frame.LocatedMessage.inFiles files message with
  | some msg => located "core-admission" msg
  | none => diagnostic "core-admission" message []

/-- Recover a checked Core rejection from the I/O exception shared by command-line requests. -/
def read? (message : String) : Option Json := do
  let value ← (Json.parse message).toOption
  let some phase := (value.getObjValAs? String "phase").toOption | none
  guard (phase == "core-admission" || phase == "core-declarations")
  let some code := (value.getObjValAs? String "code").toOption | none
  guard (code.startsWith "S_" && Identifier.valid code)
  return value

end Vive.Surface.CoreRejection
