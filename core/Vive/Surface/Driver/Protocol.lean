-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.ApiJson
import Vive.Surface.Driver.Module

namespace Vive.Surface.Driver
open Lean

/-- An imported module can report a relative label for a file edited by absolute path. -/
private def diagnosticSource (input : Json) (root label : String) : IO String := do
  let entry ← ModuleGraph.overlayPath ((← IO.currentDir) / root)
  let path ← if root == label then pure entry else ModuleGraph.overlayPath (entry.parent.getD "." / label)
  let files ← IO.ofExcept (Authoring.fileOverrides input)
  if path == entry then
    if let some text := string? input "source" <|> files[root]? <|> entry.fileName.bind (files[·]?) then
      return text
  if let some text := files[label]? <|> files[path.toString]? then return text
  if let some text := (← providerBuffers entry files)[path.toString]? then return text
  let bytes ← Source.readRegularFile path
  let some text := String.fromUTF8? bytes | throw <| IO.userError "invalid UTF-8"
  return text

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
    out.putStrLn (canonicalJson r)
    return code
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (_,response) ← rpc handle line
    out.putStrLn (canonicalJson response)
    out.flush
  return 0

end Vive.Surface.Driver
