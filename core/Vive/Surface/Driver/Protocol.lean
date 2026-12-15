-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonOutput.Document
import Vive.Surface.Driver.Module

namespace Vive.Surface.Driver
open Lean

/-- An imported module can report a relative label for a file edited by absolute path. -/
private def diagnosticSource (input : Json) (root label : String) : IO String := do
  let req ← FileRequest.read root input
  if root == label || label == req.path.toString then return req.text
  let path ← ModuleGraph.overlayPath (req.entry.parent.getD "." / label)
  if path == req.entry then return req.text
  Source.Snapshot.fetch path req.files none

/-- Error payloads retain the authored token for editor clients. The public diagnostic
    record and exit status remain the same as the CLI. -/
private def errorRecord (input : Json) (e : IO.Error) : IO (UInt32 × Json) := do
  let (code,record) := failure e
  let some d := field? record "diagnostic" | return (code,record)
  let root := (string? input "path").getD "<source>"
  let label := (string? d "source").getD root
  try
    let source ← diagnosticSource input root label
    let line ← IO.ofExcept <| d.getObjValAs? Nat "line"
    let col ← IO.ofExcept <| d.getObjValAs? Nat "column"
    let some text := (source.splitOn "\n")[line-1]? | return (code,record)
    let some tokens := (Vive.Surface.lex label text line).toOption | return (code,record)
    let some start := tokens.findIdx? (·.column == col) | return (code,record)
    let mut token := tokens[start]!.text
    let mut index := start + 1
    -- The parser joins qualified names into one reference at its first token.
    if Identifier.valid token then
      while index + 1 < tokens.size && tokens[index]!.text == "." && Identifier.valid tokens[index+1]!.text do
        token := token ++ "." ++ tokens[index+1]!.text
        index := index + 2
    return (code,record.setObjVal! "token" (toJson token))
  catch _ => return (code,record)

def rpc (handle : Json → IO Json) (input : String) : IO (UInt32 × Json) := do
  match JsonInput.parse input with
  | .error msg => return (3,json [("error",toolError msg)])
  | .ok value =>
    try return (0,json [("result",← handle value)])
    catch e =>
      let (code,record) ← errorRecord value e
      return (code,json [("error",record)])

def protocol (handle : Json → IO Json) (serve : Bool) : IO UInt32 := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  if !serve then
    let mut data := ""
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      data := data ++ line
    let (code,r) ← rpc handle data
    out.putStrLn (JsonOutput.canonical r)
    return code
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (_,response) ← rpc handle line
    out.putStrLn (JsonOutput.canonical response)
    out.flush
  return 0

end Vive.Surface.Driver
