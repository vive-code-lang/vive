-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Driver.Fingerprint
import Vive.Surface.Driver.Wire
import Vive.Core.Declarations

open Lean Vive Vive.Surface

private def inspect (source provider : System.FilePath) (receipt : Option String) : IO Json := do
  let files ← Source.load provider
  let catalog := Provider.Catalog.ofInterface (← IO.ofExcept (Core.Declarations.ofFiles files))
  let graph ← ModuleGraph.load source (standalone := true)
  let checked := Frontend.admit graph (some catalog) {refusalEvidence := true}
  let newest ← Source.load provider
  unless newest.sourceTexts == files.sourceTexts && newest.aliases == files.aliases && (← graph.unchanged) do
    throw (IO.userError "input closures changed during inspection")
  let fallback := fun status fields =>
    if receipt.isSome then Json.mkObj [("status", "stale")] else Json.mkObj (("status", status) :: fields)
  let .error error := checked | return fallback "checked" []
  let (message, details) := Operations.Diagnostics.separateDetails error
  let some diagnostic := Driver.diagnostic? message | throw (IO.userError message)
  let some details := details | return fallback "unsupported" [("diagnostic", diagnostic)]
  unless (details.getObjValAs? String "kind").toOption == some "owner-refusal-evidence/1" do
    return fallback "unsupported" [("diagnostic", diagnostic)]
  let sources := graph.modules.map fun m => (m.path, m.source)
  let snapshot := Driver.apiFingerprint (toJson (sources, graph.logicalFiles, files.sourceTexts, files.aliases))
  let address := Driver.apiFingerprint (Json.arr #["owner-refusal-evidence/1", "normal",
    toJson Lean.versionString, toJson snapshot, diagnostic, details])
  if let some expected := receipt then
    if expected != address then return Json.mkObj [("status", "stale")]
  let body ← if receipt.isSome then pure details else IO.ofExcept (details.getObjVal? "summary")
  return Json.mkObj [("status", if receipt.isSome then "expanded" else "explained"),
    ("receipt", toJson address), ("diagnostic", diagnostic), ("evidence", body)]

def main (args : List String) : IO UInt32 := do
  let usage := "OwnerRefusal.lean SOURCE PROVIDER [--expand RECEIPT]"
  if args == ["--help"] then IO.println usage; return 0
  let some (source, provider, receipt) := (match args with
    | [s,p] => some (s,p,none)
    | [s,p,"--expand",key] => some (s,p,some key)
    | _ => none) | IO.eprintln usage; return 2
  try
    IO.println (← inspect source provider receipt).compress
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1
