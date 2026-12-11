-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Index
import ViveProofs.Parser.Family.Scope.Resolution

/-! The provider prepass and the frame interface apply the same
    overlay rule. If the headers contain the collected family
    tables, the two views of the direct imports agree at each key. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files FrameInterface FamilyMap)
open Vive.Surface.Frame (DeclarationFamily)
open Std (HashMap)

namespace Scope

abbrev Headers := HashMap String FrameInterface

def Provides (headers : Headers) (name dep : String) (d : DeclarationFamily) :=
  (headers.getD dep {}).families[name]? = some d

theorem include_iff (base source : FrameInterface) (n : String) :
    (base.includeProvider source).families[n]? = (source.families[n]? <|> base.families[n]?) := overlay _ _ _

private theorem read (headers : Headers) (ds) (base : FrameInterface) :
    (List.foldl (fun (out : FrameInterface) dep => out.importFields (headers.getD dep {})) base ds).families[n]? = some d ↔
      Search (Provides headers n) ds (base.families[n]? = some ·) d := by
  refine fold (f:=fun (out : FrameInterface) dep => out.importFields (headers.getD dep {}))
    (lookup:=fun (h : FrameInterface) v => h.families[n]?=some v) ?_
  intro env file value
  dsimp only
  rw [show (env.importFields (headers.getD file {})).families = env.families.union (headers.getD file {}).families from rfl,
    overlay,choose]
  rfl

theorem provider_iff :
    (FrameInterface.importProviders calls ds headers origins paths).families[n]? = some d ↔ Last (Provides headers n) ds d := by
  have used := read headers ds {calls} (n:=n) (d:=d)
  have key := used.trans (Search.no_initial (by simp [Empty]))
  unfold FrameInterface.importProviders; dsimp only; split <;> exact key

def Aligned (headers : Headers) (env : FamilyMap) := ∀ file, (headers.getD file {}).families = env.getD file {}

private theorem aligned {files : Files} (match_ : Aligned headers env) (found : files.availableFamilies = .ok env) :
    Provides headers key = Offers files key := by
  funext file v
  apply propext
  unfold Provides Offers
  rw [match_ file,HashMap.getD_eq_getD_getElem?]
  simp only [←available_iff found]
  cases env[file]? <;> simp

theorem imported_interface {files : Files} (match_ : Aligned headers env) (found : files.availableFamilies = .ok env) :
    let ds := files.dependencies.getD file []
    (FrameInterface.importProviders calls ds headers origins paths).families[n]? = some d ↔ Imported files file n d := by
  dsimp only
  rw [provider_iff,aligned match_ found]
  rfl

end Scope

end ViveProofs.Parser.Family
