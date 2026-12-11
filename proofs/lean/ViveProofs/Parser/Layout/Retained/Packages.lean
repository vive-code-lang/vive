-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Packages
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

private theorem package_read {lookup : SourceLookup}
    (ok : packageSource names (PackageSources.of names schemas a) proc lookup = .ok (some (.framed worker)))
    (same : bare worker = bare s) : PackageFrame a lookup.origin proc.name s := by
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
    · rename_i readers prepared
      change a.sources.index?.map (packageReaders names schemas a) = some readers at prepared
      obtain ⟨index,found,rfl⟩ := Option.map_eq_some.mp prepared
      dsimp only [packageReaders,Readers.of] at ok
      split at ok
      · cases ok
      obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨reader,mapped,ok⟩ := bind_ok ok
      cases reader with
      | none => cases ok
      | some reader =>
        dsimp only [Vive.Core.deferredIndex,Thunk.get,Thunk.mk] at mapped
        unfold Except.map at mapped
        split at mapped
        · cases mapped
        rename_i choice picked
        obtain ⟨unit,selected,rfl⟩ := Option.map_eq_some.mp (Except.ok.inj mapped)
        rw [selected] at picked
        obtain ⟨listed,path⟩ := named_entry picked
        simp only [packageFrames,List.mem_filterMap] at listed
        obtain ⟨input,mem,selected⟩ := listed
        obtain ⟨pending,stored,selected⟩ := Option.bind_eq_some.mp selected
        obtain ⟨info,located,selected⟩ := Option.bind_eq_some.mp selected
        obtain ⟨ctx,named,selected⟩ := bind_ok (Option.some.inj selected)
        cases selected
        obtain ⟨authored,hit,ok⟩ := bind_ok ok
        split at ok <;> cases ok
        have origin := (Option.some.inj path).symm
        exact .inr ⟨index,found,input,mem,pending,stored,info,located,ctx,named,origin,
          origin ▸ (registered hit).atWorker same⟩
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
  refine ⟨q,mem,key,a,who,proc,asked,?_⟩
  rcases entry with ⟨text,read,source⟩ | pending
  · exact .inl ⟨text,read,source.logical logical⟩
  · exact .inr pending

end ViveProofs.Parser.Layout.Retained
