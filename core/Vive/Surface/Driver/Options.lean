-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire

namespace Vive.Surface.Driver
open Lean

def usage := "surface/vive (check|api|signature|core-api|emit-core|emit-core-export|emit-core-unit|emit-core-exports|run|build|build-lib|edit|context) FILE [--entry NAME] [--calls inline|shared|auto] [--inputs VALUE... | --inputs JSON_ARRAY] [-o PATH | --output PATH] [--map FILE] [--core-library FILE]"

structure Options where
  operation : String
  path : String
  entry : Option String := none
  entries : Array String := #[]
  output : Option System.FilePath := none
  sourceMap : Option System.FilePath := none
  outputDir : Option System.FilePath := none
  exportName : Option String := none
  provider : Option String := none
  inputs : Array Json := #[]
  calls : String := "inline"
  opt : String := "2"
  linkLayout : Option String := none
  lake : Option String := none
  coreQuery : Option String := none
  select : Array String := #[]
  within_ : Bool := false
  bundle : Bool := false
  deriving Inhabited

def commands := ["check","api","signature","core-api","emit-core","emit-core-export","emit-core-unit",
  "emit-core-exports","run","build","build-lib"]

private def argument (text : String) : Bool := !text.startsWith "--" && text != "-o"

/-- Accept the same unquoted inputs as package calls, or one JSON array. -/
private def inputArray (args : List String) : Except String (Array Json) := do
  let values : List Json ← args.mapM fun arg => do
    if let some n := arg.toInt? then return integerJson n
    if arg.startsWith "hex:" || arg.startsWith "span:" then return .str arg
    Json.parse arg
  match values with
  | [.arr xs] => return xs
  | _ => return values.toArray

private partial def flags (o : Options) : List String → Except String Options
  | [] => return o
  | "--within" :: rest => flags {o with within_ := true} rest
  | "--bundle" :: rest => flags {o with bundle := true} rest
  | "--inputs" :: rest => do
    let (values,rest) := rest.span argument
    flags {o with inputs := ← inputArray values} rest
  | "--entries" :: rest => do
    let (names,rest) := rest.span argument
    if names.isEmpty then throw "--entries requires at least one entry name"
    flags {o with entries := o.entries ++ names.toArray} rest
  | key :: v :: rest => do
    let o ← match key with
      | "--entry" => pure (if o.operation == "emit-core-exports" then {o with entries := o.entries.push v} else {o with entry := some v})
      | "-o" | "--output" => pure {o with output := some ⟨v⟩}
      | "--output-dir" => pure {o with outputDir := some ⟨v⟩}
      | "--map" => pure {o with sourceMap := some ⟨v⟩}
      | "--export-name" => pure {o with exportName := some v}
      | "--core-library" => pure {o with provider := some v}
      | "--calls" => do
        unless ["inline","shared","auto"].contains v do throw "expected --calls inline, shared or auto"
        pure {o with calls := v}
      | "--opt" => do
        unless ["0","2","s"].contains v do throw "expected --opt 0, 2 or s"
        pure {o with opt := v}
      | "--link-layout" => do
        unless v == "compact" do throw "expected --link-layout compact"
        pure {o with linkLayout := some v}
      | "--core-query" => do
        unless ["compiled","interpreted"].contains v do throw "expected --core-query compiled or interpreted"
        pure {o with coreQuery := some v}
      | "--lake" => pure {o with lake := some v}
      | "--select" => pure {o with select := o.select.push v}
      | _ => throw s!"unknown option {key}"
    flags o rest
  | [key] => throw s!"missing value for {key}"

def options (args : List String) : Except String Options := do
  let op :: path :: rest := args | throw usage
  unless commands.contains op do throw usage
  let o ← flags {operation := op,path} rest
  if o.exportName.isSome && !["emit-core-export","build-lib"].contains op then
    throw "--export-name is supported only by emit-core-export or build-lib"
  if !o.select.isEmpty && op != "core-api" then throw "--select requires core-api"
  let providerQuery := o.provider.isSome || op == "core-api" || op == "build-lib"
  if o.lake.isSome && !providerQuery then throw "--lake requires core-api, build-lib or --core-library"
  if o.within_ && op != "core-api" then throw "--within requires core-api"
  if o.coreQuery.isSome && !providerQuery then throw "--core-query requires core-api, build-lib or --core-library"
  if !o.entries.isEmpty && !["build-lib","emit-core-exports"].contains op then throw "--entries requires build-lib"
  if o.linkLayout.isSome && op != "build-lib" then throw "--link-layout requires build-lib"
  if o.calls != "inline" && !["emit-core-export","emit-core-exports","build-lib"].contains op then
    throw s!"--calls {o.calls} is supported only by emit-core-export or build-lib"
  if op == "build" && o.output.isNone then throw "build requires --output"
  if op == "build-lib" && o.output.isNone then throw "build-lib requires --output DIR"
  if o.provider.isSome && ["emit-core-export","emit-core-unit"].contains op && o.output.isNone then
    throw "library emission requires --output to anchor relative Core imports"
  if ["emit-core-export","emit-core-unit","build-lib"].contains op && !o.inputs.isEmpty then
    throw s!"{op} binds inputs at runtime; omit --inputs"
  return o

def Options.request (o : Options) : Json :=
  Json.mkObj ([("operation",toJson o.operation),("path",toJson o.path),("inputs",toJson o.inputs),
    ("calls",toJson o.calls)] ++ [("entry",o.entry),("provider",o.provider),("exportName",o.exportName),
    ("outputDir",(o.output.map fun f => (f.parent.getD ".").toString))].filterMap fun (n,v) => v.map (fun s => (n,toJson s)))

end Vive.Surface.Driver
