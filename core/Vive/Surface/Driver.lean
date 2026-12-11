-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.ApiJson
import Vive.Surface.Driver.Options
import Vive.Surface.Driver.Protocol
import Vive.Surface.Driver.Request
import Vive.Surface.Authoring

namespace Vive.Surface.Driver
open Lean _root_.System

private def host (args : List String) : IO UInt32 := do
  let script := (← IO.appDir) / "../../../../surface/tools/driver_host.py"
  let child ← IO.Process.spawn {cmd := "python3",args := #[script.toString] ++ args.toArray}
  child.wait

private def request (session? : Option Core.Declarations.Session) (r : Json) :=
  handle r (fun op obj => Authoring.request op obj session?) session?

private def dispatch (o : Options) : IO UInt32 := do
  let req := o.request.setObjVal! "opt" o.opt
  let req := if let some out := o.output then req.setObjVal! "output" (toJson out.toString) else req
  let result ← request none req
  if let some dest := o.sourceMap then
    let mappings ← IO.ofExcept <| result.getObjVal? "mappings"
    let filename := (FilePath.mk o.path).fileName.getD o.path
    let metadata := ["core_entry","call_selection"].filterMap fun name =>
      (field? result name).map fun value => (name,value)
    let record := json ([("source",toJson filename),("mappings",mappings)] ++ metadata)
    IO.FS.writeFile dest (record.pretty ++ "\n")
  match o.operation with
  | "emit-core" | "emit-core-export" | "emit-core-unit" =>
    let text ← stringField result "core"
    if let some out := o.output then IO.FS.writeFile out text else IO.print text
  | "run" | "build" =>
    let out ← IO.ofExcept <| result.getObjVal? "observation"
    IO.println out.compress
    if string? out "status" == some "trap" then return 1
  | "api" => IO.println (apiStdout result)
  | _ => IO.println result.compress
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
      (← IO.getStderr).putStrLn record.compress
      return code

end Vive.Surface.Driver
