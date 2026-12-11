-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import Vive.Surface.Frame.Callable
import Vive.Surface.Frame.Pending
import Vive.Surface.Pipeline.Model
import Vive.Surface.Lowering.Emit

namespace Vive.Surface.Package

structure InputFile where
  disk : String
  module : String
  contents : String
  parsed : Option ParsedModule := none
  framed : Option Frame.Pending := none
  definitions : List (String × Nat) := []
  deriving Inhabited

structure Inputs where
  scope : Scope
  modules : Array Interface
  units : Array InputFile
  paths : Array String
  frameCalls : Std.HashMap String Frame.Callable

def Inputs.localModules (inputs : Inputs) := Std.HashSet.ofList (inputs.modules.toList.map (·.origin))

/-- Source paths already assigned to local files and shared type headers. -/
def Inputs.occupied (i : Inputs) :=
  Std.HashSet.ofList (i.units.toList.map InputFile.disk ++ i.scope.modules.toList.map (·.2.path))

def Inputs.consumer (inputs : Inputs) := (inputs.modules[0]?.map (·.package)).getD ""

def Inputs.usesProvider (inputs : Inputs) := inputs.units.any fun unit =>
  unit.parsed.any fun m => m.declarations.any fun d =>
    match d.value with
    | .projection .. | .function {body := .provider ..,..} | .function {body := .operation ..,..} |
      .function {body := .signature,..} => true
    | _ => false

structure SourceIndex where
  units : Array InputFile
  functions : Array CheckedFunction
  types : TypeEnv
  layouts : Std.HashMap String ProcedureLayout := {}
  providers : Provider.Plans := {}
  ownership : Ownership.Plans := {}
  deriving Inhabited

def Inputs.localSources (inputs : Inputs) := inputs.units.filter (·.parsed.isSome)

/-- Local bodies keep their file. An imported scheme has no disk
    entry in the consumer and uses the first local file in manifest order. -/
structure SourcePaths where
  first : Option String
  localFiles : Std.HashSet String

def SourcePaths.ofFiles (files : Array InputFile) : SourcePaths :=
  ⟨files[0]?.map (·.disk),files.foldl (fun seen f => seen.insert f.disk) (.emptyWithCapacity files.size)⟩

def SourcePaths.path? (r : SourcePaths) (authored : String) : Option String :=
  if r.localFiles.contains authored then some authored else r.first

structure CompiledFiles where
  signatures : Std.HashMap String Frame.Callable := {}
  compiled : Std.HashMap String Source.Module := {}

def annotate (names : Std.HashMap String String) (sealed : Std.HashSet String) (d : Source.Declaration) :=
  let d := {d with sourceName? := d.procedure.bind fun proc => names[proc.name]?}
  match d.header.words with
  | "private" :: "variant" :: n :: args =>
    if sealed.contains n then {d with header := {d.header with content := "sealed" :: "variant" :: n :: args}} else d
  | _ => d

def CompiledFiles.place (files : SourcePaths) (wrappers : Pipeline.Declarations)
    (names : Std.HashMap String String) (sealed : Std.HashSet String)
    (result : CompiledFiles) (row : String × Array Source.Declaration) : Result CompiledFiles := do
  let ds := row.2 ++ wrappers.getD row.1 #[]
  if ds.isEmpty then return result
  let some path := files.path? row.1 | throw "a demanded package scheme requires a local Source consumer"
  let ds := ds.map (annotate names sealed)
  let mut signatures := result.signatures
  for d in ds do
    if let some p := d.procedure then
      unless signatures.contains p.name do
        let (_,call) ← Frame.Callable.ofProcedure d.header p
        signatures := signatures.insert p.name call
  let previous := (result.compiled[path]?).map (·.declarations) |>.getD #[]
  return ⟨signatures,result.compiled.insert path ⟨some path,previous ++ ds,[]⟩⟩

def CompiledFiles.collect (files : SourcePaths) (wrappers : Pipeline.Declarations)
    (names : Std.HashMap String String) (sealed : Std.HashSet String)
    (signatures : Std.HashMap String Frame.Callable) (rows : Array (String × Array Source.Declaration)) :
    Result CompiledFiles :=
  rows.foldlM (place files wrappers names sealed) {signatures}

end Vive.Surface.Package
