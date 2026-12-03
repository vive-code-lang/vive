-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Services.Reader
import ViveProofs.Supplied.Snapshot

/-! The lexical interpreter starts with text and import bindings.
    Reconstructing a library builds each frame from its defining
    document. Mixed modules admit value bodies with the signatures
    of their referenced place procedures. -/
namespace ViveProofs.Expressions
open Vive.Core Vive.Compiler.Correspondence

structure Documents where
  texts : Vive.Source.Texts
  dependencies : Std.HashMap String (List String)
  lexicalTexts : Std.HashMap String String
  imports : Std.HashMap String Vive.Surface.ModuleCapture

def Documents.capture (f : Vive.Source.Files) : Documents :=
  ⟨f.texts,f.dependencies,f.lexicalTexts,f.surfaceCaptures⟩

def Documents.files (d : Documents) : Result Vive.Source.Files :=
  let src : Vive.Source.Files := {texts := d.texts, dependencies := d.dependencies, lexicalTexts := d.lexicalTexts}
  src.restore d.imports.toList.toArray

def Documents.declarations (d : Documents) : Result Program := do
  let src ← d.files
  return (← Vive.Frontend.declarations (← src.modules)).program

def Documents.graph (d : Documents) : Result Vive.Surface.ModuleGraph := do
  let some (path,text) := d.texts.head? | throw "missing root document"
  if let some paths := d.imports[path]? then
    return ← Vive.Surface.ModuleGraph.restore paths (d.lexicalTexts.insertMany d.texts)
  if Vive.Surface.Frame.isModule text then
    let ⟨values,places⟩ ← Vive.Surface.readModuleParts path text (some path)
    let graph := Vive.Surface.ModuleGraph.single path text values
    return {graph with frames := graph.frames.insert graph.root places}
  return Vive.Surface.ModuleGraph.single path text (← Vive.Surface.parseModule path text)

namespace Clients

structure Text where
  library : Documents
  client : Vive.Surface.ModuleCapture
  documents : Std.HashMap String String

def Text.capture (s : Supplied.Snapshot) : Text :=
  ⟨.capture s.library,s.client,s.documents⟩

structure Sources where
  client : Vive.Surface.Frontend
  library : Lexical.Services.Declarations
  direct : Lexical.Services.Direct := {}

private def service (p : Program) : Result Lexical.Services.Declarations := do
  let procs ← p.procs.mapM ValueInputs.expand
  return ⟨{p with procs},[]⟩

def Text.read (d : Text) : Result Sources := do
  let lib ← d.library.declarations
  let api ← Declarations.ofProgram lib
  let graph ← Vive.Surface.ModuleGraph.restore d.client d.documents
  let client ← Vive.Surface.Frontend.admit graph (some (.ofInterface api))
  return {client,library := ← service lib}

def sources (s : Supplied.Snapshot) := (Text.capture s).read

def standalone (d : Documents) : Result Sources := do
  let g ← d.graph
  let (graph,direct) := if g.frames.isEmpty then (g,{}) else Vive.Source.valueCalls g
  let client ← Vive.Surface.Frontend.admit graph
  let lib ← if direct.isEmpty then pure default else d.declarations
  return {client,library := ← service lib,direct}

end Clients
end ViveProofs.Expressions
