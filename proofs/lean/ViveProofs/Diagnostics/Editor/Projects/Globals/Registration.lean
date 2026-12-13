-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Identities
import ViveProofs.Diagnostics.Editor.Projects.Publication

/-! An indexed declaration belongs to a captured document and a returned module. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Admitted SourceRequest)
open Vive.Surface.Frame (TypeNames)
open Vive.Source (Declaration)
open Projects (Map)

abbrev ids (a : Admitted) := Vive.Compiler.Package.privateNames a.product.image.members

/-- Registration at a physical declaration, after recovering the
    original names of nominal types in its signature. -/
inductive Header (a : Admitted) (types : TypeNames) (d : Declaration) (doc : Document) : String → Symbol → Prop
  | procedure (callable : (types.declaration d).procedure = some p) (entry : Entry (ids a) doc (types.declaration d) p k s) :
      Header a types d doc k s
  | nominal (known : TypeNames.declared? (types.declaration d) = some n)
      (read : doc.findName n (types.declaration d).header.number (types.declaration d).header.column = some t) :
      Header a types d doc ((TypeNames.declared? d).getD n) (doc.symbol t .struct (String.intercalate " " (types.declaration d).nominalWords))

inductive Registration (r : SourceRequest) (a : Admitted) (docs : Map) : String → Symbol → Prop
  | physical_ (unit_ : m ∈ a.modules) (decl : d ∈ m.declarations)
      (live : docs[d.header.file.getD ""]? = some doc) (source : Header a types d doc k s) : Registration r a docs k s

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
