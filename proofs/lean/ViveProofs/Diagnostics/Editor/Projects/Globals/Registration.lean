-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Identities
import ViveProofs.Diagnostics.Editor.Projects.Publication

/-! Registration means that a published symbol came from a listed physical or parsed logical declaration in a captured package document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Admitted SourceRequest)
open Vive.Surface (ParsedModule Decl Token)
open Vive.Surface.Frame (TypeNames)
open Vive.Surface.Package (Names)
open Vive.Source (Declaration)
open Projects (Map)

inductive Included (r : SourceRequest) (a : Admitted) (docs : Map) : String → ParsedModule → Prop
  | interface_ (member : spec ∈ r.logicalModules.getD []) (disk : spec.interface = some file)
      (read : docs[Project.documentKey r file]? = some doc) (parse : Vive.Surface.parseModule file doc.map.source .interface = .ok parsed) :
      Included r a docs file parsed
  | unit_ (source : a.sources.index? = some info) (member : unit ∈ info.units) (parse : unit.parsed = some parsed) :
      Included r a docs unit.disk parsed

def lexicalScope (a : Admitted) (owner : Vive.Surface.Package.Interface) (file : String) : Names :=
  ⟨a.sources.scope,owner,file,a.sources.privateNames.getD file {}⟩

abbrev ids (a : Admitted) := Vive.Compiler.Package.privateNames a.product.image.members

/-- Registration at a physical declaration, after recovering the
    original names of nominal types in its signature. -/
inductive Header (a : Admitted) (types : TypeNames) (d : Declaration) (doc : Document) : String → Symbol → Prop
  | procedure (callable : (types.declaration d).procedure = some p) (entry : Entry (ids a) doc (types.declaration d) p k s) :
      Header a types d doc k s
  | nominal (known : TypeNames.declared? (types.declaration d) = some n)
      (read : doc.findName n (types.declaration d).header.number (types.declaration d).header.column = some t) :
      Header a types d doc ((TypeNames.declared? d).getD n) (doc.symbol t .struct (String.intercalate " " (types.declaration d).header.words))

inductive Registration (r : SourceRequest) (a : Admitted) (docs : Map) : String → Symbol → Prop
  | physical_ (unit_ : m ∈ a.modules) (decl : d ∈ m.declarations)
      (live : docs[d.header.file.getD ""]? = some doc) (source : Header a types d doc k s) : Registration r a docs k s
  | logical (member : Included r a docs file parsed) (decl : d ∈ parsed.declarations)
      (live : docs[Project.documentKey r file]? = some doc) (provider : a.sources.scope.module? parsed.name.text = .ok owner) :
      Registration r a docs ((lexicalScope a owner file).local d.name.text) (declaration doc d)

def All (r : SourceRequest) (a : Admitted) (docs : Map) (symbols : Symbols) :=
  ∀ (k : String) (s : Symbol), symbols[k]? = some s → Registration r a docs k s

theorem All.inserted (ok : All r a docs symbols) (entry : Registration r a docs k s) : All r a docs (symbols.insert k s) := by
  intro key sym hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · rename_i eq;rw [←eq_of_beq eq,←Option.some.inj hit];exact entry
  · exact ok _ _ hit

end Projects.Globals

end ViveProofs.Diagnostics.Editor
