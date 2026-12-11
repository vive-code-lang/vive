-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Retained.Files

/-! Package lookups select the first admitted image publishing the
    checked worker. A logical body comes from that image's direct
    snapshot or an indexed mixed file in the same package. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Compiler.Package (Admitted)
open Vive.Core.Result (bind_ok)

def Indexed (a : Admitted) (file proc : String) (s : Frame.Source) :=
  ∃ index, a.sources.index? = some index ∧
    ∃ input ∈ index.units.toList, ∃ unit, input.framed = some unit ∧
      ∃ info, a.sources.infos.find? (·.disk == input.disk) = some info ∧
        ∃ ctx, info.names a.sources.scope = .ok ctx ∧ file = ctx.owner.package ++ "/" ++ input.disk ∧
          Registered unit file proc s

def PackageEntry (read : SnapshotReader) (a : Admitted) (file proc : String) (s : Frame.Source) :=
  (∃ text, a.sources.direct[file]? = some text ∧ read text file proc s) ∨ Indexed a file proc s

abbrev PackageBody := PackageEntry FromText
abbrev PackageFrame := PackageEntry Payload

private theorem package_read (ok : packageSource names schemas (PackageSources.of names schemas a) q proc resolve = .ok (some (.framed worker)))
    (same : bare worker = bare s) : PackageFrame a q.decl.origin proc.name s := by
  unfold packageSource at ok
  dsimp only at ok
  split at ok
  · rename_i doc found
    obtain ⟨source,_,mem,made⟩ := document_source found
    obtain ⟨_,read,ok⟩ := bind_ok ok
    cases ok
    rw [made] at read
    exact .inl ⟨source,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,payload read same⟩
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    split at ok
    · rename_i input prepared
      change a.sources.index?.map (PackageInput.of names a) = some input at prepared
      obtain ⟨index,found,rfl⟩ := Option.map_eq_some.mp prepared
      split at ok
      · cases ok
      obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨⟨disk,frames⟩,picked,got⟩ := (search _ _).mp ok
      have listed := picked.member
      simp only [PackageInput.of,List.mem_filterMap] at listed
      obtain ⟨input,mem,match_⟩ := listed
      obtain ⟨unit,prepared,pair⟩ := Option.map_eq_some.mp match_
      cases pair
      dsimp only at got
      split at got
      · rename_i info lookup
        obtain ⟨ctx,names,got⟩ := bind_ok got
        split at got
        · cases got
        rename_i path
        obtain ⟨_,_,got⟩ := bind_ok got
        obtain ⟨authored,hit,got⟩ := bind_ok got
        split at got <;> cases got
        exact .inr ⟨index,found,input,mem,unit,prepared,info,lookup,ctx,names,by simpa using path,
          (registered hit).atWorker same⟩
      · cases got
    · cases ok

def publisher (sources : List Admitted) (name : String) :=
  sources.find? fun a => a.product.image.members.any (·.signature.name == name)

/-- The retained file belongs to the first matching admitted image.
    Projections are traced to their original worker names. -/
theorem package_frame (ok : (packageCatalog sources p units).lookup n = .ok (some (.framed s))) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ a, publisher sources n = some a ∧
      (Synthetic s ∨ ∃ proc, Requested n s proc ∧ PackageFrame a q.decl.origin proc s) := by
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
    rcases projection_origin cell with generated | ⟨proc,resolve,worker,name,same,body⟩
    · exact ⟨q,member,rfl,a,first,.inl generated⟩
    exact ⟨q,member,rfl,a,first,.inr ⟨proc.name,name,package_read body same⟩⟩
  · cases cell

theorem package_origin (ok : (packageCatalog sources p units).lookup n = .ok (some (.framed s))) (logical : Logical s) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ a, publisher sources n = some a ∧
      ∃ proc, Requested n s proc ∧ PackageBody a q.decl.origin proc s := by
  obtain ⟨q,mem,key,a,who,origin⟩ := package_frame ok
  rcases origin with generated | ⟨proc,asked,entry⟩
  · simp [Logical,generated.physical] at logical
  refine ⟨q,mem,key,a,who,proc,asked,?_⟩
  rcases entry with ⟨text,read,source⟩ | pending
  · exact .inl ⟨text,read,source.logical logical⟩
  · exact .inr pending

end ViveProofs.Parser.Layout.Retained
