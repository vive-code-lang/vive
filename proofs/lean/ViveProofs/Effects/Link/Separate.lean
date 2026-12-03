-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Identity
import ViveProofs.Inference.Templates.Exports

/-! A published numeric scheme and a checked concrete function
    cannot have the same key. The first is an open declaration;
    the second is monomorphic or in the reserved instance space. -/
namespace ViveProofs.Effects.Link
open Vive.Surface
open Inference.Persistence (original_of_name)
open Inference.Templates (checkPrepared_scheme_name checkPrepared_original)

private def allDecls (xs : Units) := xs.toList.flatMap (fun u => u.2.declarations.toList)

private theorem same_decl (ok : DistinctNames (linkedNames units)) (u_ : u ∈ units) (d_ : d ∈ u.2.declarations)
    (v_ : v ∈ units) (e_ : e ∈ v.2.declarations) (eq : d.name.text = e.name.text) : d = e := by
  have keys : ((allDecls units).map (·.name.text)).Nodup := by
    simpa [allDecls,List.map_flatMap,linkedNames,labels] using ok.unique
  exact unique_key _ _ keys (List.mem_flatMap.mpr ⟨_,Array.mem_toList.mpr u_,Array.mem_toList.mpr d_⟩)
    (List.mem_flatMap.mpr ⟨_,Array.mem_toList.mpr v_,Array.mem_toList.mpr e_⟩) eq

def Separate (m : CheckedModule) := ∀ f ∈ m.functions, ∀ s ∈ m.numericSchemes, s.decl.name.text ≠ f.decl.name.text

theorem prepared_separate (ok : Elaboration.checkPrepared units env ext pub = .ok out)
    (names : DistinctNames (linkedNames units)) : Separate out := by
  intro f member s hit eq
  obtain ⟨_,t,u,here,d,mem,key,desc⟩ := (checkPrepared_scheme_name ok _).mp ⟨s,hit,eq⟩
  have name : f.decl.name.text ∈ linkedNames units :=
    List.mem_flatMap.mpr ⟨u,Array.mem_toList.mpr here,List.mem_map.mpr ⟨d,Array.mem_toList.mpr mem,key⟩⟩
  obtain ⟨_,slot⟩ := Array.mem_iff_getElem?.mp member
  obtain ⟨w,source,_,value⟩ := checkPrepared_original ok slot (original_of_name (names.plain _ name))
  obtain ⟨v,owner,e,position,fn,decl,closed,rfl⟩ := (Generation.work_iff ..).mp (Array.mem_of_getElem? source)
  have same := same_decl names here mem owner position (key.trans (congrArg (fun x : Decl => x.name.text) value))
  have empty : fn.typeParameters = #[] := by simpa using closed
  simp [Inference.Templates.described,Inference.Templates.candidate,same,decl,empty] at desc

private theorem retained (h : Separate a) (views : SameBodies a b) (schemes : a.numericSchemes = b.numericSchemes) :
    Separate b := by
  intro row mem s hit
  obtain ⟨f,here,view⟩ := views.symm.member mem
  rw [←(body_fields view).1]
  exact h f here s (schemes.symm ▸ hit)

theorem restored_separate (load : ModuleGraph.restore c docs = .ok g) (ok : Frontend.admit g provider opts = .ok front) :
    Separate front.checked := by
  by_cases ordinary : front.operations = none
  · obtain ⟨xs,linked,exp,link,_,_,_,raw,after,read,done_,_,same⟩ := prepared_units ok ordinary
    have names : DistinctNames (linkedNames linked.units) := (linked_keys link).symm ▸ (expanded_identifiers load exp).keys
    have schemes : raw.numericSchemes = after.numericSchemes := by rw [(check_success.mp done_).2]; rfl
    exact retained (prepared_separate read names) ((admitted_bodies done_).trans same.bodies) (schemes.trans same.schemes)
  simp [Separate,(operations_empty ok ordinary).2]

end ViveProofs.Effects.Link
