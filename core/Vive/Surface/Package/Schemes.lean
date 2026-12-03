-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Resolve

namespace Vive.Surface.Package

/-- Public scheme names from the whole scope. Definitions from other
    packages enter the consumer pipeline as isolated logical units. -/
structure RequiredUnits where
  names : Std.HashSet String := {}
  units : Array (String × ParsedModule) := #[]

namespace RequiredUnits

def path (m : Interface) (name : String) := m.origin ++ "/" ++ name ++ ".vive"

def add (scope : Scope) (localModules : Std.HashSet String) (m : Interface)
    (out : RequiredUnits) (name : String) (scheme : SourceScheme) : Result RequiredUnits := do
  let names := out.names.insert (memberName m.package m.name name)
  if localModules.contains m.origin then return {out with names}
  let file := path m name
  return ⟨names,out.units.push (file,← linked scope m file scheme.unit)⟩

def load (scope : Scope) (localModules : Std.HashSet String) : Result RequiredUnits :=
  scope.modules.foldM (init := {}) fun out _ m => m.schemes.foldM (add scope localModules m) out

/-- Public instances include the consuming package identity because
    multiple packages may request the same archive declaration. -/
def instanceSymbol (consumer : Option String) (worker : String) : String :=
  let owner := match consumer with
    | some pkg => Identifier.component pkg ++ "_"
    | none => ""
  "mixed_instance_" ++ owner ++ Identifier.component worker

def symbol (required : RequiredUnits) (consumer : String) (targets : Std.HashMap String String)
    (f : CheckedFunction) : String :=
  match f.templateOrigin with
  | some origin =>
    let owner := if required.names.contains origin.declaration then some consumer else none
    instanceSymbol owner f.decl.name.text
  | none => targets.getD f.decl.name.text f.decl.name.text

end RequiredUnits
end Vive.Surface.Package
