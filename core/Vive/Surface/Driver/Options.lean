-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire

namespace Vive.Surface.Driver
open Lean

def usage := "surface/vive (check|api|signature|core-api|emit-core|emit-core-export|emit-core-unit|emit-core-exports|run|build|build-lib|edit|context) FILE [--entry NAME] [--calls inline|shared|auto] [--inputs VALUE... | --inputs JSON_ARRAY] [-o PATH | --output PATH] [--debug | --debug-info] [--map FILE] [--core-library FILE]"

structure Options where
  operation : String
  path : String
  entry : Option String := none
  output : Option System.FilePath := none
  sourceMap : Option System.FilePath := none
  exportName : Option String := none
  provider : Option String := none
  inputs : Array Json := #[]
  calls : String := "inline"
  opt : String := "2"
  debug : Bool := false
  debugInfo : Bool := false
  lake : Option String := none
  coreQuery : Option String := none
  deriving Inhabited

def commands := ["check","api","signature","emit-core","emit-core-export","emit-core-unit","run","build"]

private def argument (text : String) : Bool := !text.startsWith "--" && text != "-o"

private partial def flags (o : Options) : List String → Except String Options
  | [] => return o
  | "--debug" :: rest => flags {o with debug := true} rest
  | "--debug-info" :: rest => flags {o with debugInfo := true} rest
  | "--within" :: _ => throw "--within requires core-api"
  | "--inputs" :: rest => do
    let (values,rest) := rest.span argument
    let inputs ← inputResult "<source>" (Site.atPosition 1 1) (inputArray values)
    flags {o with inputs} rest
  | key :: v :: rest => do
    let o ← match key with
      | "--entry" => pure {o with entry := some v}
      | "-o" | "--output" => pure {o with output := some ⟨v⟩}
      | "--map" => pure {o with sourceMap := some ⟨v⟩}
      | "--export-name" => pure {o with exportName := some v}
      | "--core-library" => pure {o with provider := some v}
      | "--calls" => do
        unless ["inline","shared","auto"].contains v do throw "expected --calls inline, shared or auto"
        pure {o with calls := v}
      | "--opt" => do
        unless ["0","2","s"].contains v do throw "expected --opt 0, 2 or s"
        pure {o with opt := v}
      | "--entries" | "--link-layout" => throw s!"{key} requires build-lib"
      | "--core-query" => do
        unless ["compiled","interpreted"].contains v do throw "expected --core-query compiled or interpreted"
        pure {o with coreQuery := some v}
      | "--lake" => pure {o with lake := some v}
      | "--select" => throw "--select requires core-api"
      | _ => throw s!"unknown option {key}"
    flags o rest
  | [key] => throw s!"missing value for {key}"

def options (args : List String) : Except String Options := do
  let op :: path :: rest := args | throw usage
  unless commands.contains op do throw usage
  let o ← flags {operation := op,path} rest
  if o.exportName.isSome && op != "emit-core-export" then
    throw "--export-name is supported only by emit-core-export or build-lib"
  if o.lake.isSome && o.provider.isNone then throw "--lake requires core-api, build-lib or --core-library"
  if o.coreQuery.isSome && o.provider.isNone then throw "--core-query requires core-api, build-lib or --core-library"
  if o.calls != "inline" && op != "emit-core-export" then
    throw "use --calls with emit-core-export, emit-core-exports or build-lib"
  if (o.debug || o.debugInfo) && op != "build" then throw "--debug and --debug-info require build"
  if op == "build" && o.output.isNone then throw "build requires --output"
  if o.provider.isSome && ["emit-core-export","emit-core-unit"].contains op && o.output.isNone then
    throw "library emission requires --output to anchor relative Core imports"
  if ["emit-core-export","emit-core-unit"].contains op && !o.inputs.isEmpty then
    throw s!"{op} binds inputs at runtime; omit --inputs"
  return o

def Options.request (o : Options) : Json :=
  let dir := o.output.map fun f => (f.parent.getD ".").toString
  let options := [("entry",o.entry),("provider",o.provider),("exportName",o.exportName),("outputDir",dir)]
  Json.mkObj ([("operation",toJson o.operation),("path",toJson o.path),
    ("inputs",toJson o.inputs),("calls",toJson o.calls),
    ("debug",toJson o.debug),("debugInfo",toJson o.debugInfo),
    ("observationOnly",toJson o.sourceMap.isNone),("includeMap",toJson o.sourceMap.isSome)] ++
    options.filterMap fun (n,v) => v.map (fun s => (n,toJson s)))

end Vive.Surface.Driver
