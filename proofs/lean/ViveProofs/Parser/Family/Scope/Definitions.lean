-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Published

/-! A nested invocation can select a private definition. The provider's
    own source scope takes precedence over bindings from its archive.
    Each selected key still leads back to an authored template. -/
namespace ViveProofs.Parser.Family.Scope
open Std (HashMap)
open Vive.Source (Files Symbols)
open Vive.Surface.Frame (DeclarationFamily DeclarationFamilies)

def providerNames (files : Files) (provider : String) : Option Symbols :=
  (files.names[provider]?.map (·.templates)) <|> (files.templateBindings[provider]?.map (·.templates))

def Definition (files : Files) (provider name : String) (d : DeclarationFamily) :=
  ∃ src original, (d.file,src) ∈ files.texts ∧
    ((providerNames files provider).bind (·[name]?)) = some (issuedKey files d.file original) ∧
    Collection.Origin d.file src original d

private theorem merge (a b : HashMap String α) : a.insertMany b = a.union b := by
  rw [HashMap.union,HashMap.fold_eq_foldl_toList,←Vive.Analysis.insertMany_foldl]
  simp only [HashMap.insertMany,Std.DHashMap.Const.insertMany,Std.DHashMap.Internal.Raw₀.Const.insertMany,
    HashMap.forIn_eq_forIn_toList]

theorem defined (loaded : files.availableFamilies = .ok table)
    (owner : ((files.templateScopes table {}).get path).definitions[provider]? = some env)
    (found : env[name]? = some d) : Definition files provider name d := by
  unfold Files.templateScopes at owner
  split at owner
  · simp at owner
  · let bind := fun (names : Symbols) => names.filterMap fun _ key => (registry files table)[key]?
    have scope : (providerNames files provider).map bind = some env := by
      simp only [merge,overlay,Vive.Analysis.Associations.lookup_map] at owner
      unfold providerNames
      cases own : files.names[provider]? <;> cases archive : files.templateBindings[provider]? <;>
        simpa [own,archive,bind,registry,issuedKey] using owner
    obtain ⟨names,hit,rfl⟩ := Option.map_eq_some'.mp scope
    simp only [bind,Optimization.Parameters.Overrides.filterMap,Option.bind_eq_some,registry_iff] at found
    obtain ⟨key,granted,reg⟩ := found
    obtain ⟨src,original,retained,same,origin⟩ := reg.source loaded
    exact ⟨src,original,retained,by simp [hit,granted,same],origin⟩

end ViveProofs.Parser.Family.Scope
