-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

private def request (r : Json) := handle r Authoring.request

private def dispatch (o : Options) : IO UInt32 := do
  let req := o.request.setObjVal! "opt" o.opt
  let req := if let some out := o.output then req.setObjVal! "output" (toJson out.toString) else req
  let result ← request req
  if let some dest := o.sourceMap then
    let mappings ← IO.ofExcept <| result.getObjVal? "mappings"
    let filename := (FilePath.mk o.path).fileName.getD o.path
    let record := json ([("source",toJson filename),("mappings",mappings)] ++
      (field? result "call_selection").toList.map (fun s => ("call_selection",s)))
    IO.FS.writeFile dest (record.pretty ++ "\n")
  match o.operation with
  | "emit-core" | "emit-core-export" | "emit-core-unit" =>
    let text ← stringField result "core"
    if let some out := o.output then IO.FS.writeFile out text else IO.print text
  | "run" | "build" =>
    let out ← IO.ofExcept <| result.getObjVal? "observation"
    IO.println out.compress
    if string? out "status" == some "trap" then return 1
  | _ => IO.println result.compress
  return 0

def run (args : List String) : IO UInt32 := do
  match args with
  | ["request"] => return ← protocol request false
  | ["serve"] => return ← protocol request true
  | [] | ["--help"] | ["-h"] => IO.println usage; return 0
  | "edit" :: _ => return ← host args
  | _ =>
    unless args.head?.any (fun s => ["check","api","core-api","emit-core","emit-core-export","emit-core-unit","emit-core-exports","run","build","build-lib"].contains s) do
      (← IO.getStderr).putStrLn usage
      return 2
    try
      let opts ← IO.ofExcept <| options args
      if ["core-api","emit-core-exports","build-lib"].contains opts.operation then return ← host args
      return ← dispatch opts
    catch e =>
      let (code,record) := failure e
      (← IO.getStderr).putStrLn record.compress
      return code

end Vive.Surface.Driver
