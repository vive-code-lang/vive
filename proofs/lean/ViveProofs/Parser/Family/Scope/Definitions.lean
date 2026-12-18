-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Published

/-! A nested invocation can select a private definition. The provider's
    own source scope takes precedence over bindings from its archive.
    Each selected key still leads back to an authored template. -/
namespace ViveProofs.Parser.Family.Scope
open Vive.Source (Files Symbols)
open Vive.Surface.Frame (DeclarationFamily)

def providerNames (files : Files) (provider : String) : Option Symbols :=
  (files.names[provider]?.map (·.templates)) <|> (files.templateBindings[provider]?.map (·.templates))

def Definition (files : Files) (provider name : String) (d : DeclarationFamily) :=
  ∃ src original, (d.file,src) ∈ files.texts ∧
    ((providerNames files provider).bind (·[name]?)) = some (issuedKey files d.file original) ∧
    Collection.Origin d.file src original d

theorem defined (loaded : files.availableFamilies = .ok table)
    (found : ((files.templateScopes table {}).get path).defined? provider name = some d) :
    Definition files provider name d := by
  unfold Files.templateScopes at found
  split at found
  · simp [Vive.Surface.Frame.TemplateScope.defined?] at found
  · change (((files.definitionScope? provider).bind (·.templates[name]?)).bind ((registry files table)[·]?)) = some d at found
    rw [Option.bind_eq_some] at found
    simp only [registry_iff] at found
    obtain ⟨key,granted,reg⟩ := found
    obtain ⟨src,original,retained,same,origin⟩ := reg.source loaded
    refine ⟨src,original,retained,?_,origin⟩
    unfold Files.definitionScope? at granted
    unfold providerNames
    cases live : files.names[provider]? <;> cases saved : files.templateBindings[provider]? <;> simp_all

end ViveProofs.Parser.Family.Scope
