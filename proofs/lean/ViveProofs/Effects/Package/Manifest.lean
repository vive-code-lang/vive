-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Origin
import ViveProofs.Effects.Package.Emission

/-! Public effect names in compact signature reports originate at
    the exact acquired declaration or the public terminal it forwards. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface Vive.Surface.Package
open Transport (Reported effects)
open Signatures (qualified)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M}

def keyOf (b : Bundle) (d : Decl) := b.spec.name ++ "." ++ d.name.text

namespace Captured

variable {pkg : String} {ordinary : List String} {specs : List ModuleSpec} {docs : List Lean.Json} {t : Trace M} {out : Inputs}
variable (c : Captured o pkg ordinary specs docs t out)

include c

theorem sent (read : prepare out provider retain deps_ = .ok final_) (b_ : b ∈ t.bundles) :
    ∃ m ∈ out.modules, m.package = pkg ∧ m.name = b.spec.name ∧ Closed t.scope b.catalog m ∧
      out.scope.module? b.spec.name = .ok m ∧ Emission.Sent final_.logical m := by
  obtain ⟨m,mem,pkg_,name,closed,loc⟩ := c.module_ b_
  exact ⟨m,mem,pkg_,name,closed,loc,Emission.prepared_header read c.exported.2.1.loaded mem⟩

theorem direct (read : prepare out provider retain deps_ = .ok final_) (b_ : b ∈ t.bundles)
    (from_ : From b body u) (mem : d ∈ u.declarations) (decl : d.value = .function f)
    (pub : d.isPublic) (ground : f.typeParameters = #[]) (ordinary_ : ¬Collection.alias f)
    (asked : req = none ∨ req = some (keyOf b d))
    (query : callableSignatures pkg final_.logical req = .ok report) :
    Reported report (keyOf b d) (Collection.names f) := by
  obtain ⟨m,_,id_,name,closed,_,published⟩ := c.sent read b_
  have key_ : qualified m d.name.text = keyOf b d := by simp [Signatures.qualified,keyOf,name]
  rw [←key_] at asked ⊢
  rw [←id_] at query
  exact published.direct ((c.catalog.admitted _ b_).includes from_) closed mem decl pub ground ordinary_ asked query

theorem forwarded (read : prepare out provider retain deps_ = .ok final_) (b_ : b ∈ t.bundles)
    (from_ : From b body u) (request : Collection.SourceAlias body u d)
    (asked : req = none ∨ req = some (keyOf b d))
    (query : callableSignatures pkg final_.logical req = .ok report) :
    ∃ owner n leaf, Below t.scope (owner,n) (b.catalog,d.name.text) ∧ owner.members[n]? = some leaf ∧ leaf.public ∧
      Origin docs t.bundles owner leaf ∧ Reported report (keyOf b d) (effects leaf) := by
  obtain ⟨m,_,id_,name,closed,_,published⟩ := c.sent read b_
  have key_ : qualified m d.name.text = keyOf b d := by simp [Signatures.qualified,keyOf,name]
  rw [←key_] at asked ⊢
  rw [←id_] at query
  obtain ⟨owner,n,leaf,steps,known,found,vis,reported⟩ :=
    published.forwarded ((c.catalog.admitted _ b_).includes from_) closed request asked query
  exact ⟨owner,n,leaf,steps,found,vis,c.origin known found vis,reported⟩

end Captured

/-- The full loader and compiler supply registry ownership at the
    normal query boundary. The returned effect list belongs to the
    selected source module in the manifest. -/
theorem input_query (read : runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) inputs)
    (made : prepare inputs provider retain deps_ = .ok out) (mem : m ∈ inputs.modules) (public_ : f ∈ Transport.exported m)
    (select : req = none ∨ req = some (qualified m f.name.text)) (query : callableSignatures pkg out.logical req = .ok result) :
    Reported result (qualified m f.name.text) (effects f) := by
  obtain ⟨_,_,capture_⟩ := input_files read
  obtain ⟨_,known,addresses⟩ := capture_.exported
  have same := addresses.2 _ (Array.mem_toList.mpr mem)
  rw [←same] at query
  exact Emission.prepared_query made known.loaded mem public_ select query

end ViveProofs.Effects.Package.Manifest
