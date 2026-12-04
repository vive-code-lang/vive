-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Forms
import ViveProofs.Effects.Package.Manifest.Inventory
import ViveProofs.Effects.Package.Types.Path

/-! Each public header in a prepared module has the effect syntax
    of its terminal declaration. Source grammar fixes that syntax
    to the empty grant or the singleton spawn grant. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Manifest (Read Captured)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {n : String}

def Valid (m : Interface) := ∀ (k : String) hdr, m.members[k]? = some hdr → hdr.public → Legal hdr.effects

def Imports (docs : List Lean.Json) := ∀ doc ∈ docs, ∀ m, Interface.fromApi doc = .ok m → Valid m

theorem accepted (cap : Captured o pkg ordinary specs docs trace i) (incoming : Imports docs) (known : Known trace.scope m) : Valid m := by
  rcases cap.known known with ⟨b,mem,rfl⟩|⟨doc,visible,load⟩
  · intro k hdr slot pub
    have h := cap.catalog.admitted _ mem
    obtain ⟨_,role,u,src,d,item,fn,r,val,_,_,_,rfl⟩ := (h.public pub).mp slot
    obtain ⟨_,_,_,_,read⟩ := h.read src
    exact (parsed_form read item val).2
  exact incoming _ visible _ load

theorem valid (cap : Captured o pkg ordinary specs docs trace i) (incoming : Imports docs) (known : Known i.scope m) : Valid m := by
  by_cases local_ : m.origin ∈ (Manifest.Inventory.mk pkg specs docs).owned
  · obtain ⟨b,mem,done_⟩ := cap.public_source (cap.local_ known local_)
    have owner := cap.source_scope.2 _ (cap.incoming mem)
    intro k hdr slot pub
    obtain ⟨_,_,_,_,path⟩ := Types.contract cap.source_scope.1 owner ((done_.member ..).mp slot)
    rw [path.effects]
    exact accepted cap incoming path.known _ _ path.lookup (path.public pub)
  obtain ⟨j,_,load⟩ := Manifest.archive cap.deps (show Known trace.deps m by rw [Known,←cap.declared local_]; exact known)
  exact incoming _ (by assumption) _ load

end ViveProofs.Effects.Package.Grants
