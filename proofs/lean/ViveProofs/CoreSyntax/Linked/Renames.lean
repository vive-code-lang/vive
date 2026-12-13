-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FileNames
import ViveProofs.CoreSyntax.Layouts.Order

namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (FileNames Module)

/-- A successful module link preserves the source file and transforms each
    declaration at its original ordinal using the same lexical bindings. -/
theorem link_rows {names : FileNames} (linked : names.link unit calls = .ok out) :
    out.file = unit.file ∧ Layouts.Matches (fun a b => names.linkDeclaration calls a = .ok b)
      unit.declarations.toList out.declarations.toList := by
  simp only [FileNames.link,Header.bind_iff,pure,Except.pure,Except.ok.injEq] at linked
  obtain ⟨_,mapped,rfl⟩ := linked
  exact ⟨rfl,Layouts.Matches.array (fun _ _ h => h) mapped⟩

end ViveProofs.CoreSyntax.Linked
