-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Published

/-! A nested invocation can select a private definition. The provider's
    own source scope takes precedence over bindings from its archive.
    Each selected key still leads back to an authored template. -/
namespace ViveProofs.Parser.Family.Scope
open Vive.Source (Files Symbols)
open Vive.Surface.Frame (DeclarationFamily DeclarationFamilies)

def providerNames (files : Files) (provider : String) : Option Symbols :=
  (files.names[provider]?.map (·.templates)) <|> (files.templateBindings[provider]?.map (·.templates))

/-- A supplied fragment keeps the key of its provider's alias, even if
    distinct archived declarations have the same physical location. -/
theorem supplied_key {files : Files} {table : Vive.Source.FamilyMap} {packed : DeclarationFamilies}
    {supplier? : Option String} {path name key : String}
    (indexed : ¬(table.isEmpty && packed.isEmpty))
    (grant : ((providerNames files (supplier?.getD path)).bind (·[name]?)) = some key) :
    ((files.templateScopes table packed).get path).target supplier? name = key := by
  unfold providerNames at grant
  simp only [Files.templateScopes,if_neg indexed,grant,Option.getD_some]

def Definition (files : Files) (provider name : String) (d : DeclarationFamily) :=
  ∃ src original, (d.file,src) ∈ files.texts ∧
    ((providerNames files provider).bind (·[name]?)) = some (issuedKey files d.file original) ∧
    Collection.Origin d.file src original d

theorem defined (loaded : files.availableFamilies = .ok table)
    (owner : ((files.templateScopes table {}).get path).definitions[provider]? = some env)
    (found : env[name]? = some d) : Definition files provider name d := by
  unfold Files.templateScopes at owner
  split at owner
  · simp at owner
  · let bind := fun (names : Symbols) => names.filterMap fun _ key => (registry files table)[key]?
    have scope : (providerNames files provider).map bind = some env := by
      simp only [HashMaps.lookup_insertMany,Vive.Analysis.Associations.lookup_map] at owner
      unfold providerNames
      rw [Option.map_orElse,Option.map_map,Option.map_map]
      exact owner
    obtain ⟨names,hit,rfl⟩ := Option.map_eq_some'.mp scope
    simp only [bind,Optimization.Parameters.Overrides.filterMap,Option.bind_eq_some,registry_iff] at found
    obtain ⟨key,granted,reg⟩ := found
    obtain ⟨src,original,retained,same,origin⟩ := reg.source loaded
    exact ⟨src,original,retained,by simp [hit,granted,same],origin⟩

end ViveProofs.Parser.Family.Scope
