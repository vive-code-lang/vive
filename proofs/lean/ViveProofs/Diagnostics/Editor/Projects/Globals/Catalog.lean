-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Registration
import ViveProofs.Diagnostics.Editor.State.Loops

/-! An indexed symbol has a source header in the same admitted image. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Admitted)
open Vive.Surface.Frame (TypeNames)

theorem catalog (a : Admitted) (docs : Map) : All a docs (Project.catalog a docs).1 := by
  unfold Project.catalog
  simp only [bind,pure,Id.instMonad,Id.run,←Array.forIn_toList]
  generalize (forIn a.sources.scope.modules _ _ : Id TypeNames) = published
  generalize raw : (forIn a.modules _ _ : Id Symbols) = symbols
  have base : All a docs symbols := by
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
      cases read : doc.typeSite? (types.declaration d) n
      · exact good
      exact good.inserted (.physical_ unit_ decl owner (.nominal kind read))
    rename_i p
    dsimp only
    cases sym : Project.procedureSymbol (Vive.Compiler.Package.privateNames a.product.image.members) (m.file.getD "") doc (types.declaration d) p
    · exact good
    rename_i pair
    obtain ⟨id_,sym_⟩ := pair
    obtain ⟨entry⟩ := procedure_iff.mp sym
    exact good.inserted (.physical_ unit_ decl owner (.procedure call entry))
  exact base

end Projects.Globals

end ViveProofs.Diagnostics.Editor
