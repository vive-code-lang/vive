-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Readers
import ViveProofs.Expressions.Packages.Input
import Vive.Compiler.Correspondence.Lexical.Services.Verifier

/-! Collect the package's resolved values, imported procedures and their
    nominal call signatures. The value interpreter uses the checked source
    functions before lowering and the explicit split exits in the interface. -/
namespace ViveProofs.Expressions.Packages
open Vive.Core Vive.Compiler.Correspondence

open Vive.Compiler

structure Meaning where
  origins : Std.HashMap String String
  sourceNames : Std.HashMap String String
  bodies : Std.HashMap String Expression.Source
  services : Lexical.Services.Declarations

private def raw (t : Text) (inputs : Vive.Surface.Package.Inputs) (members : Vive.Surface.Package.PhysicalMembers) :
    Result (List Vive.Source.Module) := do
  let mut modules := #[]
  for disk in t.ordinary do
    modules := modules.push (← Vive.Source.parseCore (← t.get disk) (some (t.origin disk)))
  for unit in inputs.units do
    if unit.parsed.isSome then continue
    let owner ← inputs.scope.module? unit.module
    let (src,info,_,_) ← Vive.Surface.Package.coreSource inputs.scope owner members.layouts unit.disk unit.contents unit.definitions
    let f ← Vive.Source.parseCore src (some (t.origin unit.disk))
    modules := modules.push (← Vive.Surface.Package.linkCore (← info.names inputs.scope) f)
  return modules.toList

private def services (local_ : List Vive.Source.Module) (archives : List Package.Unit) : Result Lexical.Services.Declarations := do
  let external ← Package.link archives
  let (src,_) ← Vive.Frontend.packageDeclarations local_ (archives.flatMap (·.headers))
  let procs ← src.program.procs.mapM ValueInputs.expand
  return ⟨{src.program with procs := procs ++ external.procs.map (·.decl)},external.methods⟩

def Text.read (t : Text) : Result Meaning := do
  let inputs ← t.manifest
  let deps ← t.dependencies
  let catalogue ← if inputs.usesProvider then
    pure (some (Vive.Surface.Provider.Catalog.ofInterface (← Package.declarations deps))) else pure none
  let ⟨required,src,checked,members⟩ ← inputs.declarations catalogue (← Package.dependencyCalls deps)
  let some p := checked.pipeline | throw "package contains no value declarations"
  let symbol := required.symbol inputs.consumer src.targets
  let frames := members.frames p symbol
  let names := Vive.Surface.Package.sourceLabels inputs p symbol src.privateNames
  let ids := Std.HashMap.ofList (frames.toList.map fun (n,l) => (l.name,n))
  let values := valueDeclarations p frames (fun key => some (ids.getD key key))
  let library ← services (← raw t inputs members) deps
  let paths := Vive.Surface.Package.SourcePaths.ofFiles inputs.localSources
  let origins := values.map fun _ s => t.origin ((paths.path? s.fn.path).getD s.fn.path)
  return ⟨origins,names,values,library⟩

namespace Meaning

def catalog (m : Meaning) : Catalog :=
  {bodies := m.bodies.map fun _ s => Thunk.pure (.ok (some (.value s)))}

def contracts (m : Meaning) : Lexical.Contracts :=
  let c := m.catalog
  let scripts := m.services.script
  let all := Lexical.Services.fromScripts scripts m.services.scope.procs.length
  fun owner name loans => (Lexical.Services.component c scripts (fun _ => Lexical.Services.interpret all) owner name loans).toOption

def program (m : Meaning) := (Lexical.Borrowed.Program.catalog m.catalog).supply m.contracts

def format (m : Meaning) (k : String) := (Lexical.Borrowed.plans m.catalog k).encoding

def symbols (m : Meaning) (input : Checked) (named : Selection.Names) : String → String :=
  let identifiers := Definitions.index input
  fun key =>
    let name := (m.bodies[key]?).elim key fun src =>
      let n := (src.layouts[key]?).elim key (·.name)
      (identifiers.resolve (m.origins.getD key src.fn.path) n).getD n
    Lexical.physical named name

def verifier (m : Meaning) : Lexical.Verifier m.program :=
  let p := Lexical.Borrowed.Program.catalog m.catalog
  Lexical.Borrowed.Verifier.supply p (Lexical.Borrowed.catalogVerifier m.catalog) m.contracts

def verify (m : Meaning) (input g : Checked) (names : Selection.Names) (key target : String) :=
  Lexical.Borrowed.verify m.verifier g (m.symbols input names) key target (nominal := true) (encoding := m.format key)

end Meaning

end ViveProofs.Expressions.Packages
