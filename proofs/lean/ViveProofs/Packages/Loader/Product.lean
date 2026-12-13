-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Load
import ViveProofs.Diagnostics.Editor.Execution

/-! The product returned by the public package loader was issued by admission of its returned modules. -/
namespace ViveProofs.Packages.Loader

open Vive.Compiler.Package
open ViveProofs.Diagnostics.Editor (Returned)


/-- The builder and editor call the same producer with the previous rows supplied for reuse. -/
theorem admitted_product (run : Returned (admitSources r deps old overlay) u a v) :
    admit (r.issuer a.sources) a.modules deps ⟨old,r.memoRecords⟩ a.sources.origins a.sources.hidden
      (r.dataSymbols.getD []) = .ok a.product := by
  unfold admitSources at run
  obtain ⟨loaded,_,_,run⟩ := Returned.then_.mp run
  cases loaded
  dsimp only [LoadedSources.admit] at run
  obtain ⟨⟨value,children⟩,produced,run⟩ := Returned.before.mp run
  have made := congrArg (fun r : Vive.Core.Result (Product × Bool) => r >>= fun x => pure x.1)
    (Vive.Core.Result.of_mapError produced)
  simp only [withDeclarations,bind_assoc,pure_bind,bind_pure] at made
  repeat' first
    | (cases (Returned.given.mp run).1; exact made)
    | obtain ⟨_,_,_,run⟩ := Returned.then_.mp run
    | split at run

end ViveProofs.Packages.Loader
