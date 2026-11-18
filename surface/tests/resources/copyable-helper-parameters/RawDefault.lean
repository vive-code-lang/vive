-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Provider.Load

open Vive.Surface

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def containsText (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def helper (admitted : Frontend) (localName : String) : Except String String := do
  let matches_ := admitted.linked.origins.toList.filter fun (_,origin) =>
    origin.moduleName == admitted.graph.root && origin.name == localName
  let [(name,origin)] := matches_
    | throw s!"expected exactly one defining origin for {localName}"
  unless !origin.public do throw s!"expected private helper {localName}"
  return name

private def closedValue (env : TypeEnv) (ty : Ty) : Bool :=
  Elaboration.Templates.scalarOrResult env ty || Ownership.copyableRecordShape env ty ||
    Ownership.copyableOutcomeShape env ty

private def refused (result : Except String Unit) (label : String) : IO Unit := do
  match result with
  | .ok _ => throw (IO.userError s!"{label}: aggregate parameters unexpectedly admitted")
  | .error why => do
    require (containsText why "S_UNSUPPORTED") s!"{label}: unexpected refusal: {why}"

private def admitted (file : System.FilePath) (provider : Provider.Catalog)
    (source : Option String := none) : IO Frontend := do
  let graph <- ModuleGraph.load file source
  let result <- IO.ofExcept (Frontend.admit graph (some provider))
  require (graph.modules.size == 1 && result.provider.isSome && !result.ownership.isEmpty)
    "expected the actual standalone resource graph/provider"
  return result

private def treatment (packet : System.FilePath) (provider : Provider.Catalog)
    (shape kind : String) : IO Unit := do
  let checked <- admitted (packet / s!"{shape}-{kind}.vive") provider
  let env := checked.checked.types
  let functions := checked.checked.functions
  let scalarName <- IO.ofExcept (helper checked "safe_score")
  IO.ofExcept (Elaboration.Templates.checkPure env functions (Std.HashSet.ofList [scalarName]))
  let name <- IO.ofExcept (helper checked "aggregate_relay")
  let some fn := functions.find? (fun f => f.decl.name.text == name)
    | throw (IO.userError "origin did not resolve to an actual checked helper")
  let .function declaration := fn.decl.value
    | throw (IO.userError "expected an actual Source helper declaration")
  require (env.isScalar fn.result && !fn.params.all (fun p => env.isScalar p.2) &&
    fn.params.all (fun p => closedValue env p.2) && fn.effects.isEmpty &&
    declaration.params.all (fun p => p.mode == .value))
    "expected real pure closed-value parameters and a scalar result"
  let roots := Std.HashSet.ofList [name]
  -- First preserve all omitted defaults.
  refused (Elaboration.Templates.checkPure env functions roots) s!"{shape}-{kind} full default"
  -- Then admit result/locals explicitly, but OMIT the NEW parameter predicate.
  -- Only the historical ALLscalar parameter default must reject this call.
  refused (Elaboration.Templates.checkPure env functions roots "parameter default isolation"
    (some (closedValue env))) s!"{shape}-{kind} value-only opt-in"
  IO.println s!"PASS {shape}-{kind}: real admission, scalar default positive, two aggregate parameter default refusals"

private def recordMode (packet : System.FilePath) (provider : Provider.Catalog) : IO Unit := do
  let file := packet / "record-control.vive"
  let original <- IO.FS.readFile file
  let anchor := "aggregate_leaf(value:Pair,trip:Gate)->Score {"
  require ((original.splitOn anchor).length == 2) "record mode overlay anchor drift"
  let source := original.replace anchor "aggregate_leaf(edit value:Pair,trip:Gate)->Score {"
  let checked <- admitted file provider (some source)
  let leaf <- IO.ofExcept (helper checked "aggregate_leaf")
  let some fn := checked.checked.functions.find? (fun f => f.decl.name.text == leaf)
    | throw (IO.userError "mode overlay lost its checked helper")
  let .function declaration := fn.decl.value
    | throw (IO.userError "mode overlay is not an actual Source function")
  require (declaration.params[0]?.any (fun p => p.mode == .edit))
    "actual admitted record mode is not edit"
  let root <- IO.ofExcept (helper checked "aggregate_relay")
  let env := checked.checked.types
  -- This one call explicitly opts in to BOTH predicates. Copyability alone
  -- must not admit a transitive non-value parameter mode.
  refused (Elaboration.Templates.checkPure env checked.checked.functions
    (Std.HashSet.ofList [root]) "record value-mode isolation"
    (some (closedValue env)) (some (closedValue env))) "transitive edit record parameter"
  IO.println "PASS mode: real ordinary record edit helper rejected by opt-in purity; no metadata fabricated"

def main (args : List String) : IO UInt32 := do
  let [packet,providerFile] := args
    | throw (IO.userError "usage: RawDefault.lean PACKET_DIRECTORY CHECKED_CORE_PROVIDER.vive")
  let packet := System.FilePath.mk packet
  let provider <- Provider.Catalog.load (System.FilePath.mk providerFile)
  for shape in ["record","named"] do
    for kind in ["control","candidate"] do treatment packet provider shape kind
  recordMode packet provider
  IO.println "PASS parameter defaults: eight refusals, four scalar positives, one genuine record mode refusal"
  return 0
