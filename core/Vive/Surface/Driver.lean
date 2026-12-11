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

private def request (session? : Option Core.Declarations.Session) (mapped : Bool) (r : Json) :=
  handle r (fun op obj => Authoring.request op obj session?) session? mapped

private def apiHexEscape (out : String) (n : Nat) : String :=
  (out ++ "\\u").push (Nat.digitChar (n / 4096)) |>.push (Nat.digitChar (n / 256 % 16))
      |>.push (Nat.digitChar (n / 16 % 16)) |>.push (Nat.digitChar (n % 16))

private def apiQuote (out text : String) : String :=
  (text.foldl (init := out.push '"') fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | '\x08' => acc ++ "\\b"
    | '\x0c' => acc ++ "\\f"
    | c =>
      let n := c.toNat
      if n < 32 || 127 ≤ n then
        if n ≤ 0xffff then apiHexEscape acc n
        else
          let scalar := n - 0x10000
          apiHexEscape (apiHexEscape acc (0xd800 + scalar / 1024)) (0xdc00 + scalar % 1024)
      else acc.push c).push '"'

/-- Historical public `api` stdout, separate from request framing and fingerprint input. -/
private partial def apiStdout (out : String) : Json → String
  | .obj fields =>
    let (out, _) := fields.fold (fun (acc, first) k v =>
      let acc := if first then acc else acc ++ ", "
      (apiStdout (apiQuote acc k ++ ": ") v, false)) (out.push '{', true)
    out.push '}'
  | .arr entries =>
    let (out, _) := entries.foldl (fun (acc, first) v =>
      (apiStdout (if first then acc else acc ++ ", ") v, false)) (out.push '[', true)
    out.push ']'
  | .str text => apiQuote out text
  | scalar => out ++ scalar.compress

private def dispatch (o : Options) : IO UInt32 := do
  let req := o.request.setObjVal! "opt" o.opt
  let req := if let some out := o.output then req.setObjVal! "output" (toJson out.toString) else req
  let result ← request none o.sourceMap.isSome req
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
  | "api" => IO.println (apiStdout "" result)
  | _ => IO.println result.compress
  return 0

def run (args : List String) : IO UInt32 := do
  match args with
  | ["request"] => return ← protocol (request none true) false
  | ["serve"] =>
    let session ← Core.Declarations.Session.create
    return ← protocol (request (some session) true) true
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
