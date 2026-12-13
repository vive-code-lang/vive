-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Load
import ViveProofs.Diagnostics.Editor.Execution

/-! The product returned by the public package loader was issued by admission of its returned modules. -/
namespace ViveProofs.Packages.Loader

open Vive.Compiler.Package
open ViveProofs.Diagnostics.Editor (Returned)

open Vive.Surface.Package (Prepared)
open Std (HashMap HashSet)

def origins (identity : String) (p : Prepared) :=
  HashMap.ofList (p.infos.toList.flatMap fun info => info.functions.map fun name => (name,identity ++ "/" ++ info.origin))

def hidden (p : Prepared) := HashSet.ofList (p.infos.toList.flatMap (·.privateMembers))

/-- The builder and editor call the same producer with the previous rows supplied for reuse. -/
theorem admitted_product (run : Returned (admitSources r deps old overlay) u a v) :
    admit r.identity a.modules deps ⟨old,r.memoRecords⟩ (origins r.identity a.sources) (hidden a.sources)
      (r.dataSymbols.getD []) = .ok a.product := by
  unfold admitSources at run
  obtain ⟨loaded,_,_,run⟩ := Returned.then_.mp run
  cases loaded
  dsimp only [LoadedSources.admit] at run
  obtain ⟨value,produced,run⟩ := Returned.before.mp run
  repeat' first
    | (cases (Returned.given.mp run).1; exact Vive.Core.Result.of_mapError produced)
    | obtain ⟨_,_,_,run⟩ := Returned.then_.mp run
    | split at run

end ViveProofs.Packages.Loader
