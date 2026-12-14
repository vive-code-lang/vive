-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Packages
import Vive.Compiler.Correspondence.Sources.Physical
import ViveProofs.Parser.Layout.Retained.Files

/-! Package lookups select the first admitted image publishing the
    checked worker. A logical body comes from that image's direct
    snapshot at its original file and line. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Compiler.Package (Admitted)
open Vive.Core.Result (bind_ok)

/-- An image can supply worker declarations without carrying source.
    A physical header certificate must come from an admitted module. -/
theorem package_header (cert : Physical.Certificate (packageCatalog sources p units) q) :
    ∃ a ∈ sources, ∃ m ∈ a.modules, ∃ d ∈ m.declarations, m.file = some q.decl.origin ∧
      d.header.location = q.decl.location ∧ ∃ worker, Physical.header d = .ok worker := by
  obtain ⟨ms,m,d,worker,read,mem,file,decl,site,parsed,_⟩ := cert.retained
  change Except.ok (sources.flatMap Admitted.modules) = Except.ok ms at read
  rw [← Except.ok.inj read,List.mem_flatMap] at mem
  obtain ⟨a,admitted,captured⟩ := mem
  exact ⟨a,admitted,m,captured,d,decl,file,site,worker,parsed⟩

def PackageBody (a : Admitted) (file proc : String) (s : Frame.Source) :=
  ∃ text, a.sources.direct[file]? = some text ∧
    s.environment = (a.sources.lexical.getD file {}).forBody text.sites ∧ FromText text file proc s

private theorem package_read {lookup : SourceLookup}
    (ok : packageSource names (PackageSources.of schemas a) proc lookup = .ok (some worker))
    (same : bare worker.source = bare s) : PackageBody a lookup.origin proc.name s := by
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

/-- Its type scope is the admitted publisher's view of the defining file. -/
theorem package_scope (cert : Physical.Certificate (packageCatalog sources p units) q) :
    ∃ a, publisher sources q.decl.name = some a ∧
      cert.source.environment = a.sources.lexical.getD q.decl.origin {} := by
  obtain ⟨_,lookup,_⟩ := cert.scope
  simp only [packageCatalog,Catalog.ofProgram] at lookup
  split at lookup
  · rename_i unit published
    rw [List.find?_map] at published
    obtain ⟨a,first,rfl⟩ := Option.map_eq_some.mp published
    obtain ⟨_,_,made⟩ := bind_ok lookup
    exact ⟨a,first,(congrArg Prod.fst (Except.ok.inj made)).symm⟩
  · cases lookup

/-- The retained file belongs to the first matching admitted image.
    Projections are traced to their original worker names. -/
theorem package_frame (ok : (packageCatalog sources p units).lookup n = .ok (some s)) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ a, publisher sources n = some a ∧
      (Synthetic s ∨ ∃ proc, Requested n s proc ∧ PackageBody a q.decl.origin proc s) := by
  unfold packageCatalog at ok
  obtain ⟨q,member,rfl,r,cell,rfl⟩ := catalog_retained ok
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

end ViveProofs.Parser.Layout.Retained
