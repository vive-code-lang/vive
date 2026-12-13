-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Registration
import ViveProofs.Diagnostics.Editor.State.Loops

/-! An indexed symbol has a source header in the same admitted image. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Admitted SourceRequest)
open Vive.Surface.Frame (TypeNames)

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
  exact base

end Projects.Globals

end ViveProofs.Diagnostics.Editor
