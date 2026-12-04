-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Resolve

namespace Vive.Surface.Package

/-- Public scheme names from the whole scope. Definitions from other
    packages enter the consumer pipeline as isolated logical units. -/
structure RequiredUnits where
  names : Std.HashSet String := {}
  units : Array (String × ParsedModule) := #[]

namespace RequiredUnits

open _root_.Std (HashSet)

/-- Preserve the logical dependency filename when it is free. Each
    conflict inserts another `.import` before the source extension. -/
def virtualFile (occupied : HashSet String) (stem : String) : String :=
  let file := stem ++ ".vive"
  if occupied.contains file then
    virtualFile (occupied.erase file) (stem ++ ".import")
  else file
termination_by occupied.size
decreasing_by
  have hit : occupied.contains file := by assumption
  have mem : file ∈ occupied := HashSet.mem_iff_contains.mpr hit
  have ne := HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨file,mem⟩
  simp [HashSet.isEmpty_eq_size_eq_zero] at ne
  change (occupied.erase file).size < _
  simp [HashSet.size_erase,mem,hit]
  omega

def path (m : Interface) (name : String) (occupied : HashSet String := {}) :=
  virtualFile occupied (m.origin ++ "/" ++ name)

def add (scope : Scope) (localModules : Std.HashSet String) (m : Interface)
    (out : RequiredUnits) (name : String) (scheme : SourceScheme) (occupied : HashSet String := {}) : Result RequiredUnits := do
  let names := out.names.insert (memberName m.package m.name name)
  if localModules.contains m.origin then return {out with names}
  let file := path m name occupied
  return ⟨names,out.units.push (file,← linked scope m file scheme.unit)⟩

def load (scope : Scope) (localModules : Std.HashSet String) (occupied : HashSet String := {}) : Result RequiredUnits :=
  scope.modules.foldM (init := {}) fun out _ m => m.schemes.foldM (add scope localModules m (occupied := occupied)) out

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
