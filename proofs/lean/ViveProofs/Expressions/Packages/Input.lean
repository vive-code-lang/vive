-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Load

/-! Recover the local package input from captured text and the manifest's
    resolved layout. Archives are the external boundary for imported
    signatures, numeric templates and provider implementations. -/
namespace ViveProofs.Expressions.Packages
open Vive.Core

open Vive.Compiler
open Vive.Surface.Package (ModuleSpec Inputs)

structure Text where
  identity : String
  ordinary : List String
  specs : List ModuleSpec
  files : Std.HashMap String String
  imports : List Lean.Json
  archives : List Lean.Json

namespace Text

private def external (archives : List Lean.Json) :=
  archives.flatMap fun dep =>
    let logical := (dep.getObjVal? "logical").toOption.getD .null
    ((Vive.Surface.Package.jsonPairs logical).toOption.getD []).map Prod.snd

def ofRequest (r : Package.SourceRequest) (files : Std.HashMap String String) (archives : List Lean.Json := []) : Text :=
  ⟨r.identity,r.sources,r.logicalModules.getD [],files,r.logicalImports.getD (external archives),archives⟩

def paths (r : Package.SourceRequest) :=
  r.sources ++ (r.logicalModules.getD []).flatMap fun spec =>
    spec.interface.toList ++ spec.core.getD [] ++ spec.surface.getD []

def load (r : Package.SourceRequest) (archives : List Lean.Json := []) : IO Text := do
  let root ← IO.FS.realPath r.directory
  let mut files := {}
  for n in paths r do
    let (_,text) ← Vive.Surface.Package.Manifest.readFile {} root r.identity n
    files := files.insert n text
  return ofRequest r files archives

def dependencies (t : Text) : Result (List Package.Unit) := t.archives.mapM Lean.fromJson?

def get (t : Text) (n : String) : Result String :=
  (t.files[n]?).elim (.error s!"missing document '{n}'") .ok

def origin (t : Text) (disk : String) := t.identity ++ "/" ++ disk

def key (t : Text) (module name : String) := Vive.Surface.Package.memberName t.identity module name

def manifest (t : Text) : Result Inputs := do
  let mut text := {}
  let mut headers := {}
  for spec in t.specs do
    for disk in spec.core.getD [] do
      let name := t.origin disk
      let src ← t.get disk
      text := text.insert disk (name,src)
      let frame ← Vive.Source.prepareFrame src (some name) {} true
      headers := headers.insert name frame.scope.calls
  let read := fun n => ((t.get n).map (t.origin n,·)).mapError IO.userError
  let dep ← Vive.Surface.Package.Manifest.dependencies t.imports
  let files := Vive.Surface.Package.Manifest.load ⟨t.identity,t.identity,read,⟨text,headers⟩⟩ t.ordinary t.specs dep
  files.mapError toString

end Text

end ViveProofs.Expressions.Packages
