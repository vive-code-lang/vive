-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Packages
import ViveProofs.Parser.Layout.Retained.Files

/-! Package lookups select the first admitted image publishing the
    checked worker. A logical body comes from that image's direct
    snapshot at its original file and line. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Compiler.Package (Admitted)
open Vive.Core.Result (bind_ok)

def PackageBody (a : Admitted) (file proc : String) (s : Frame.Source) :=
  ∃ text, a.sources.direct[file]? = some text ∧ FromText text file proc s

private theorem package_read {lookup : SourceLookup}
    (ok : packageSource names (PackageSources.of schemas a) proc lookup = .ok (some (.framed worker)))
    (same : bare worker = bare s) : PackageBody a lookup.origin proc.name s := by
  unfold packageSource at ok
  dsimp only at ok
  split at ok
  · rename_i doc found
    obtain ⟨source,_,mem,made⟩ := document_source found
    rw [made] at ok
    exact ⟨source,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,payload ok same⟩
  · cases ok

def publisher (sources : List Admitted) (name : String) :=
  sources.find? fun a => a.product.image.members.any (·.signature.name == name)

/-- The retained file belongs to the first matching admitted image.
    Projections are traced to their original worker names. -/
theorem package_frame (ok : (packageCatalog sources p units).lookup n = .ok (some (.framed s))) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ a, publisher sources n = some a ∧
      (Synthetic s ∨ ∃ proc, Requested n s proc ∧ PackageBody a q.decl.origin proc s) := by
  unfold packageCatalog at ok
  obtain ⟨q,member,rfl,cell⟩ := catalog_origin ok
  dsimp only at cell
  split at cell
  · rename_i unit published
    rw [List.find?_map] at published
    obtain ⟨a,first,rfl⟩ := Option.map_eq_some.mp published
    obtain ⟨provider,_,cell⟩ := bind_ok cell
    split at cell
    · cases cell
    obtain ⟨_,_,cell⟩ := bind_ok cell
    split at cell
    · cases cell
    obtain ⟨_,_,cell⟩ := bind_ok cell
    obtain ⟨slices,_,cell⟩ := bind_ok cell
    rcases projection_origin cell with generated | ⟨proc,lookup,worker,name,same,origin,body⟩
    · exact ⟨q,member,rfl,a,first,.inl generated⟩
    exact ⟨q,member,rfl,a,first,.inr ⟨proc.name,name,origin ▸ package_read body same⟩⟩
  · cases cell

theorem package_origin (ok : (packageCatalog sources p units).lookup n = .ok (some (.framed s))) (logical : Logical s) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ a, publisher sources n = some a ∧
      ∃ proc, Requested n s proc ∧ PackageBody a q.decl.origin proc s := by
  obtain ⟨q,mem,key,a,who,origin⟩ := package_frame ok
  rcases origin with generated | ⟨proc,asked,entry⟩
  · simp [Logical,generated.physical] at logical
  exact ⟨q,mem,key,a,who,proc,asked,entry⟩

end ViveProofs.Parser.Layout.Retained
