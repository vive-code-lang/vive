-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Provider.Load

open Vive.Surface

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def containsText (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

/-- Resolve the real private helper through this admitted graph's origins.
    No fabricated environment, checked function or provider metadata is used. -/
private def helperName (admitted : Frontend) (name : String) : Except String String := do
  let entries := admitted.linked.origins.toList.filter fun (_,origin) =>
    origin.moduleName == admitted.graph.root && origin.name == name
  let [(canonical,origin)] := entries
    | throw s!"expected exactly one defining origin for helper {name}"
  unless !origin.public do throw s!"helper {name} unexpectedly became public"
  return canonical

private def scalarControl (admitted : Frontend) : IO Unit := do
  let name <- IO.ofExcept (helperName admitted "safe")
  let roots : Std.HashSet String := Std.HashSet.ofList [name]
  -- Omit both context and the future admitted-value predicate: true defaults.
  match Elaboration.Templates.checkPure admitted.checked.types admitted.checked.functions roots with
  | .ok _ => pure ()
  | .error why => do
    throw (IO.userError s!"actual scalar helper refused the default checker: {why}")

private def aggregateDefaultRefusal (admitted : Frontend) (localName : String)
    (isRecord : Bool) : IO Unit := do
  let name <- IO.ofExcept (helperName admitted localName)
  let some fn := admitted.checked.functions.find? (fun f => f.decl.name.text == name)
    | throw (IO.userError s!"origin {name} is missing its actual checked function")
  let .function declaration := fn.decl.value
    | throw (IO.userError s!"{name} is not a Source function")
  let env := admitted.checked.types
  require (fn.effects.isEmpty && !declaration.effects.any (fun effects => !effects.isEmpty) &&
    (declaration.body matches .statements ..) &&
    fn.params.all (fun p => env.isScalar p.2) &&
    declaration.params.all (fun p => p.mode == .value))
    s!"{name} lost its ordinary pure scalar-argument helper contract"
  require (!Elaboration.Templates.scalarOrResult env fn.result &&
    (if isRecord then Ownership.copyableRecordShape env fn.result
      else Ownership.copyableOutcomeShape env fn.result))
    s!"{name} is not the actual closed aggregate-result helper"
  let roots : Std.HashSet String := Std.HashSet.ofList [name]
  -- Ownership's specialized predicate is deliberately NOT supplied here.
  match Elaboration.Templates.checkPure env admitted.checked.functions roots with
  | .ok _ => throw (IO.userError s!"default numeric purity unexpectedly admitted {name}")
  | .error why => do
    require (containsText why "S_UNSUPPORTED")
      s!"{name} default checker refused with an unexpected diagnostic: {why}"
  IO.println s!"PASS default aggregate refusal: {admitted.graph.root}.{localName}"

private def treatment (packet : System.FilePath) (provider : Provider.Catalog)
    (shape kind : String) : IO Unit := do
  let graph <- ModuleGraph.load (packet / s!"{shape}-{kind}.vive")
  let admitted <- IO.ofExcept (Frontend.admit graph (some provider))
  require (graph.modules.size == 1 && admitted.provider.isSome &&
    !admitted.ownership.isEmpty) "expected the actual standalone resource admission"
  scalarControl admitted
  aggregateDefaultRefusal admitted "pair_relay" true
  if shape == "named" then aggregateDefaultRefusal admitted "choice_relay" false
  IO.println s!"PASS actual Frontend treatment + scalar default control: {shape}-{kind}"

def main (args : List String) : IO UInt32 := do
  let [packet,providerFile] := args
    | throw (IO.userError "usage: RawDefault.lean PACKET_DIRECTORY CHECKED_CORE_PROVIDER.vive")
  let packet := System.FilePath.mk packet
  let provider <- Provider.Catalog.load (System.FilePath.mk providerFile)
  for shape in ["record","named"] do
    for kind in ["control","candidate"] do treatment packet provider shape kind
  IO.println "PASS actual default purity boundary: six aggregate refusals and four scalar controls; no checked metadata constructed"
  return 0
