-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Builder
import Vive.Core.Check.CallBoundary
import Std.Data.HashMap.Lemmas

/-! The SSA signature map and the published callee lookup agree on both exit definitions. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
private def insert (m : Signatures) (d : Proc) := m.insert d.name (signature d)

private theorem accumulates (ds : List Proc) (t : Signatures) (unique : (ds.map Proc.name).Nodup) (n : String) :
    (ds.foldl insert t)[n]? = ((ds.find? (fun d => d.name == n)).map (fun d => signature d)).orElse (fun _ => t[n]?) := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp unique
    rw [List.foldl_cons,ih _ tail]
    by_cases key : d.name = n
    · have missing : ds.find? (fun d => d.name == n) = none := List.find?_eq_none.mpr (by
        intro v mem eq
        exact no (List.mem_map.mpr ⟨v,mem,(eq_of_beq eq).trans key.symm⟩))
      simp [insert,missing,key,Option.orElse]
    simp [insert,Std.HashMap.getElem?_insert,key]

theorem signatures_eq (ds : List Proc) (unique : (ds.map Proc.name).Nodup) (n : String) :
    (signatures ds)[n]? = (findDecl? ds Proc.name n).map (fun d => signature d) := by
  let empty : Signatures := if ds.isEmpty then {} else .emptyWithCapacity ds.length
  change (ds.foldl insert empty)[n]? = _
  rw [accumulates ds empty unique n,findDecl?_eq]
  have no : empty[n]? = none := by unfold empty; split <;> simp
  cases ds.find? (fun d => d.name == n) <;> simp [Option.orElse,no]

private theorem boundary_signature (d : Proc) : signature (Admission.callBoundary d) = signature d := by
  apply Array.toList_inj.mp
  simp only [signature_toList,Admission.boundary_args,List.map_map]
  rfl

theorem bound (distinct : (raw.procs.map Proc.name).Nodup) (binding : Admission.Binds raw p)
    (described : ∀ d ∈ raw.procs, Typing.Described raw.records d) (found : (Typing.env p d plan).callee n = some q) :
    (signatures raw.procs).get! n = signature q ∧ Typing.Retained q := by
  have hit := binding n
  change (findDecl? raw.procs Proc.name n).map Admission.callBoundary = _ at hit
  obtain ⟨proc,search,rfl⟩ := Option.map_eq_some'.mp found
  rw [search] at hit
  obtain ⟨r,lookup,same⟩ := Option.map_eq_some'.mp hit
  constructor
  · rw [Std.HashMap.get!_eq_getElem!,getElem!_def,signatures_eq _ distinct,lookup]
    change signature r = signature proc.decl
    rw [←boundary_signature r,same,Function.comp_apply,boundary_signature]
  rw [findDecl?_eq] at lookup
  have roots := Admission.boundary_described.mpr (described r (List.mem_of_find?_eq_some lookup))
  rw [same] at roots
  exact (Admission.boundary_described.mp roots).retained

end ViveProofs.Optimization.Naming
