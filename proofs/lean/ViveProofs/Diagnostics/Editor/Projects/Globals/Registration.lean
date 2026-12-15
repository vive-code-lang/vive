-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Identities
import ViveProofs.Diagnostics.Editor.Projects.Publication

/-! An indexed declaration belongs to a captured document and a returned module. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Admitted)
open Vive.Surface.Frame (TypeNames)
open Vive.Source (Declaration)
open Projects (Map)

abbrev ids (a : Admitted) := Vive.Compiler.Package.privateNames a.product.image.members

/-- Registration at a physical declaration, after recovering the
    original names of nominal types in its signature. -/
inductive Header (a : Admitted) (types : TypeNames) (issuer : String) (d : Declaration) (doc : Document) : String → Symbol → Prop
  | procedure (callable : (types.declaration d).procedure = some p) (entry : Entry (ids a) issuer doc (types.declaration d) p k s) :
      Header a types issuer d doc k s
  | nominal (known : TypeNames.declared? (types.declaration d) = some n)
      (read : doc.typeSite? (types.declaration d) n = some t) :
      Header a types issuer d doc ((TypeNames.declared? d).getD n) (doc.nominalSymbol t (types.declaration d))

inductive Registration (a : Admitted) (docs : Map) : String → Symbol → Prop
  | physical_ (unit_ : m ∈ a.modules) (decl : d ∈ m.declarations)
      (live : docs[d.header.file.getD ""]? = some doc) (source : Header a types (m.file.getD "") d doc k s) : Registration a docs k s

def All (a : Admitted) (docs : Map) (symbols : Symbols) :=
  ∀ (k : String) (s : Symbol), symbols[k]? = some s → Registration a docs k s

theorem All.inserted (ok : All a docs symbols) (entry : Registration a docs k s) : All a docs (symbols.insert k s) := by
  intro key sym hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · rename_i eq;rw [←eq_of_beq eq,←Option.some.inj hit];exact entry
  · exact ok _ _ hit

end Projects.Globals

end ViveProofs.Diagnostics.Editor
