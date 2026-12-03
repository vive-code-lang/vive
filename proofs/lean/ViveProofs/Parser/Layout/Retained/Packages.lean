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

def PackageBody (a : Admitted) (file proc : String) (s : Frame.Source) :=
  (∃ text, a.sources.direct[file]? = some text ∧ FromText text file proc s) ∨ Indexed a file proc s

private theorem package_read (ok : packageSource schemas env a q proc resolve = .ok (some (.framed worker)))
    (logical : Logical worker) (same : bare worker = bare s) : PackageBody a q.decl.origin proc s := by
  unfold packageSource at ok
  dsimp only at ok
  split at ok
  · rename_i source found
    split at ok
    · obtain ⟨_,read,ok⟩ := bind_ok ok
      cases ok
      exact .inl ⟨source,found,(direct read logical).atWorker same⟩
    · obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨_,read,ok⟩ := bind_ok ok
      cases ok
      exact .inl ⟨source,found,(direct read logical).atWorker same⟩
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    split at ok
    · rename_i index found
      split at ok
      · cases ok
      obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨r,scan,ok⟩ := bind_ok ok
      have saved : r.fst = some (some (.framed worker)) → Indexed a q.decl.origin proc s := by
        rw [←Array.forIn_toList] at scan
        refine each scan (fun x => x.fst = some (some (.framed worker)) → Indexed a q.decl.origin proc s) (by simp) ?_
        intro input mem prev _ step got key
        split at got
        · rename_i unit prepared
          split at got
          · rename_i info lookup
            obtain ⟨ctx,names,got⟩ := bind_ok got
            split at got
            · cases got; cases key
            rename_i path
            obtain ⟨_,_,got⟩ := bind_ok got
            obtain ⟨authored,hit,got⟩ := bind_ok got
            split at got
            · cases got
              cases key
              exact ⟨index,found,input,mem,unit,prepared,info,lookup,ctx,names,by simpa using path,
                (registered hit).atWorker same⟩
            · cases got
          · cases got; cases key
        · cases got; cases key
      split at ok
      · cases ok
      · rename_i value stored
        cases ok
        exact .inr (saved stored)
    · cases ok

def publisher (sources : List Admitted) (name : String) :=
  sources.find? fun a => a.product.image.members.any (·.signature.name == name)

/-- The retained file belongs to the first matching admitted image.
    Projections are traced to their original worker names. -/
theorem package_origin (ok : (packageCatalog sources p units).lookup n = .ok (some (.framed s))) (logical : Logical s) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ a, publisher sources n = some a ∧
      ∃ proc, Requested n s proc ∧ PackageBody a q.decl.origin proc s := by
  unfold packageCatalog at ok
  obtain ⟨q,member,rfl,cell⟩ := catalog_origin ok
  dsimp only at cell
  split at cell
  · rename_i a children published
    have first : publisher sources q.decl.name = some a := by
      rw [List.find?_map] at published
      obtain ⟨a',first,pair⟩ := Option.map_eq_some.mp published
      cases pair
      exact first
    obtain ⟨provider,_,cell⟩ := bind_ok cell
    split at cell
    · cases cell
    obtain ⟨_,_,cell⟩ := bind_ok cell
    split at cell
    · cases cell
    obtain ⟨_,_,cell⟩ := bind_ok cell
    obtain ⟨slices,_,cell⟩ := bind_ok cell
    obtain ⟨vocab,_,cell⟩ := bind_ok cell
    obtain ⟨proc,resolve,worker,name,isLogical,same,body⟩ := projection cell logical
    exact ⟨q,member,rfl,a,first,proc,name,package_read body isLogical same⟩
  · cases cell

end ViveProofs.Parser.Layout.Retained
