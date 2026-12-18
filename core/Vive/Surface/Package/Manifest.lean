-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Surface.Package.Archive
import Vive.Surface.ModuleGraph

/-! A manifest assigns files to modules. Source discovery, lexical binding
    and body lowering use the ordinary file reader for every source. -/
namespace Vive.Surface.Package
open Lean System

structure ModuleSpec where
  name : String
  «interface» : Option String := none
  sources : List String
  deriving FromJson

def ModuleSpec.files (s : ModuleSpec) := s.interface.toList ++ s.sources

structure Inputs where
  identity : String
  directory : String
  scope : Scope := {}
  roots : Array FilePath := #[]
  owners : Std.HashMap String String := {}
  interfaces : Std.HashMap String String := {}

def Inputs.modules (i : Inputs) : Std.HashMap String Source.FileExports :=
  i.scope.names.map fun _ origin => i.scope.modules[origin]!.exports

def Inputs.perFile (i : Inputs) := i.identity == "std@1"

/-- A bundled declaration keeps its identity when another client selects
    its defining file directly instead of reaching it through a reexport. -/
def Inputs.memberOwner? (i : Inputs) (path : String) : Option String :=
  match i.owners[path]? with
  | some owner => some owner
  | none =>
    if i.perFile then
      let file := path.drop i.directory.length
      some ((file.dropRight 5).replace "/" ".")
    else none

def Inputs.symbols (i : Inputs) (path : String) : Analysis.NameIndex String :=
  let stem := match i.memberOwner? path with
    | some owner => physicalName [i.identity,owner]
    | none => physicalName [i.identity,"",path.drop i.directory.length]
  ⟨appendPart stem⟩

def dependencyAliases (dependencies : List (String × String)) : Std.HashMap String (List String) :=
  dependencies.foldl (fun m p => Analysis.prependRow m p.swap) {}

/-- Direct dependencies name a package or one selected SDK module.
    Several names can refer to the same provider. -/
def Scope.importModule (s : Scope) (aliases : Std.HashMap String (List String)) (m : Interface) : Scope :=
  let labels := (aliases.getD m.package []).map m.under ++ aliases.getD m.origin []
  {modules := s.modules.insert m.origin m, names := labels.foldl (·.insert · m.origin) s.names}

def importedScope (external : List Json) (dependencies : List (String × String)) : Result Scope :=
  let aliases := dependencyAliases dependencies
  external.foldlM (init := {}) fun s value => do
    return s.importModule aliases (← Interface.fromApi value)

def inputFiles (root : FilePath) (choices : Source.Implementations) (identity : String) (ordinary : List String)
    (specs : List ModuleSpec) (external : List Json) (dependencies : List (String × String)) : IO Inputs := do
  let scope ← IO.ofExcept (importedScope external dependencies)
  let mut inputs : Inputs := {identity, directory := root.toString ++ "/", scope}
  let specs := if ordinary.isEmpty then specs else {name := "",sources := ordinary} :: specs
  for spec in specs do
    let m : Interface := ⟨identity,spec.name,{}⟩
    if inputs.scope.modules.contains m.origin then
      throw (IO.userError s!"{identity}: duplicate module '{m.name}'")
    inputs := {inputs with scope := inputs.scope.add m true}
    for file in spec.files do
      let requested := root / file
      let original := (← ModuleGraph.overlayPath requested).toString
      unless original.startsWith inputs.directory do
        throw (IO.userError s!"{requested}: source lies outside package '{identity}'")
      let path := choices.getD original original
      if inputs.owners.contains path then throw (IO.userError s!"{identity}: duplicate source {file}")
      inputs := {inputs with roots := inputs.roots.push requested, owners := inputs.owners.insert path spec.name}
      if spec.interface == some file then
        inputs := {inputs with interfaces := inputs.interfaces.insert spec.name path}
  return inputs

end Vive.Surface.Package
