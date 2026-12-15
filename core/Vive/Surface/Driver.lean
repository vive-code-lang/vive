-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonOutput.Document
import Vive.Surface.Driver.Options
import Vive.Surface.Driver.Protocol
import Vive.Surface.Driver.Request

namespace Vive.Surface.Driver
open Lean _root_.System

private def host (args : List String) : IO UInt32 := do
  let script := (← IO.appDir) / "../../../../surface/tools/driver_host.py"
  let child ← IO.Process.spawn {cmd := "python3",args := #[script.toString] ++ args.toArray}
  child.wait

private def dispatch (o : Options) : IO UInt32 := do
  let result ← request none o.request
  if let some dest := o.sourceMap then
    let mappings ← IO.ofExcept <| result.getObjVal? "mappings"
    let filename := (FilePath.mk o.path).fileName.getD o.path
    let entry ← IO.ofExcept <| result.getObjVal? "core_entry"
    let record := json [("source",toJson filename),("mappings",mappings),("core_entry",entry)]
    IO.FS.writeFile dest (record.pretty ++ "\n")
  match o.operation with
  | "emit-core" | "emit-core-export" =>
    let text ← stringField result "core"
    if let some out := o.output then IO.FS.writeFile out text else IO.print text
  | "run" | "build" =>
    let out ← IO.ofExcept <| result.getObjVal? "observation"
    IO.println (JsonOutput.document out)
    if string? out "status" == some "trap" then return 1
  | "api" => IO.println (JsonOutput.canonical result)
  | _ => IO.println (JsonOutput.document result)
  return 0

def run (args : List String) : IO UInt32 := do
  match args with
  | ["request"] => return ← protocol (request none) false
  | ["serve"] =>
    let session ← Core.Declarations.Session.create
    return ← protocol (request (some session)) true
  | [] | ["--help"] | ["-h"] => IO.println usage; return 0
  | "edit" :: _ | "context" :: _ | "core-api" :: _ | "emit-core-exports" :: _ | "build-lib" :: _ =>
    return ← host args
  | _ =>
    unless args.head?.any commands.contains do
      (← IO.getStderr).putStrLn usage
      return 2
    try
      return ← dispatch (← IO.ofExcept <| options args)
    catch e =>
      let (code,record) := failure e
      (← IO.getStderr).putStrLn (JsonOutput.document record)
      return code

end Vive.Surface.Driver
