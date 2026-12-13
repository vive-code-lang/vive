-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Registration
import ViveProofs.Diagnostics.Editor.State.Loops

/-! Each entry in the package catalog comes from a physical source header or an included logical unit. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Admitted SourceRequest)
open Vive.Surface (ParsedModule)
open Vive.Surface.Frame (TypeNames)

abbrev Units := Array (String × ParsedModule)

def Listed (r : SourceRequest) (a : Admitted) (docs : Map) (units : Units) :=
  ∀ pair ∈ units, Included r a docs pair.1 pair.2

theorem Listed.push (all_ : Listed r a docs units) (good : Included r a docs file parsed) :
    Listed r a docs (units.push (file,parsed)) := by
  intro pair mem
  rcases Array.mem_push.mp mem with h|rfl
  · exact all_ _ h
  · exact good

private def add (r : SourceRequest) (a : Admitted) (docs : Map) (input : String × ParsedModule) (symbols : Symbols) :
    Id (ForInStep Symbols) := do
  let (file,parsed) := input
  let some doc := docs[Project.documentKey r file]? | return .yield symbols
  let .ok owner := a.sources.scope.module? parsed.name.text | return .yield symbols
  let ctx := lexicalScope a owner file
  let mut symbols := symbols
  for d in parsed.declarations.toList do
    let id := ctx.local d.name.text
    if symbols.contains id && d.value matches .function {body := .signature,..} then continue
    symbols := symbols.insert id (declaration doc d)
  return .yield symbols

private theorem valid {units : Units} (src : Listed r a docs units) (old : All r a docs tab) :
    All r a docs (forIn units.toList tab (add r a docs)) := by
  apply State.preserves _ old
  rintro ⟨file,parsed⟩ mem st known
  have included := src _ (Array.mem_toList.mp mem)
  unfold add; index_loops
  cases doc_ : docs[Project.documentKey r file]?
  · exact known
  dsimp only
  cases owner : a.sources.scope.module? parsed.name.text
  · exact known
  apply State.preserves _ known
  intro d h xs good
  dsimp only [Id.run]
  have entry := Registration.logical included (Array.mem_toList.mp h) doc_ owner
  repeat' first | exact good | exact good.inserted entry | split

theorem catalog (r : SourceRequest) (a : Admitted) (docs : Map) : All r a docs (Project.catalog r a docs).symbols := by
  unfold Project.catalog
  index_loops
  generalize names : (forIn a.sources.scope.modules.toList _ _ : Id TypeNames) = published
  generalize raw : (forIn a.modules _ _ : Id Symbols) = symbols
  have base : All r a docs symbols := by
    rw [←raw]
    apply State.preserves _ (by simp [All])
    intro m unit_ tab ok
    generalize published.insertMany _ = types
    apply State.preserves _ ok
    intro d hit tab good
    have decl := Array.mem_toList.mp hit
    dsimp only [Id.run]
    cases owner : docs[d.header.file.getD ""]?
    · exact good
    rename_i doc
    dsimp only
    cases call : (types.declaration d).procedure
    · dsimp only
      cases kind : TypeNames.declared? (types.declaration d)
      · exact good
      rename_i n
      dsimp only
      cases read : doc.findName n (types.declaration d).header.number (types.declaration d).header.column
      · exact good
      exact good.inserted (.physical_ unit_ decl owner (.nominal kind read))
    rename_i p
    dsimp only
    cases sym : Project.procedureSymbol (Vive.Compiler.Package.privateNames a.product.image.members) doc (types.declaration d) p
    · exact good
    rename_i pair
    obtain ⟨id_,sym_⟩ := pair
    obtain ⟨entry⟩ := procedure_iff.mp sym
    exact good.inserted (.physical_ unit_ decl owner (.procedure call entry))
  generalize paths : (forIn (r.logicalModules.getD []) _ _ : Id Units) = units
  have list_ : Listed r a docs units := by
    rw [←paths]
    apply State.preserves _ (by simp [Listed])
    intro spec member tab known
    dsimp only [Id.run]
    cases path : spec.interface
    · exact known
    rename_i file
    dsimp only
    cases read : docs[Project.documentKey r file]?
    · exact known
    rename_i doc
    dsimp only
    cases parsed : Vive.Surface.parseModule file doc.map.source .interface
    · exact known
    exact known.push (.interface_ member path read parsed)
  cases idx : a.sources.index?
  · exact valid list_ base
  rename_i info
  refine valid ?_ base
  apply State.preserves _ list_
  intro unit hit tab known
  dsimp only [Id.run]
  cases src : unit.parsed
  · exact known
  exact known.push (.unit_ idx (Array.mem_toList.mp hit) src)

end Projects.Globals

end ViveProofs.Diagnostics.Editor
