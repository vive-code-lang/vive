-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Signatures

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Cost.Cache (Request Job)
open Result

def Proper (d : Proc) := d.name ≠ "" ∧ Exits d

private theorem found {ds : List Proc} (h : findDecl? ds Proc.name n = some d) : d ∈ ds ∧ d.name = n := by
  rw [findDecl?_eq] at h
  exact ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩

private theorem signature (ds : List Proc) (unique : (ds.map Proc.name).Nodup) (mem : d ∈ ds) :
    (SSA.signatures ds).get! d.name = SSA.signature d := by
  have hit : (SSA.signatures ds)[d.name]? = some (SSA.signature d) := by
    apply Reselection.signature_of_list _ _ _ ⟨d,mem,rfl⟩
    intro e seen h
    have same := findDecl?_named unique seen
    rw [h,findDecl?_named unique mem] at same
    cases Option.some.inj same
    rfl
  change (SSA.signatures ds)[d.name]! = _
  rw [Std.HashMap.getElem!_eq_get!_getElem?,hit];rfl

theorem indexed (j : Job) (prepared : Request.prepare r = .ok j)
    (ok : ∀ d ∈ j.batch.program.procs, Proper d) : Indexed j.batch := by
  let ds := j.batch.program.procs
  have unique : (ds.map Proc.name).Nodup := Job.unique prepared
  have table : j.batch.signatures = SSA.signatures ds := rfl
  intro n
  have look : j.batch.callees[n]! = (findDecl? ds Proc.name n).getD default := by
    rw [←Std.HashMap.get!_eq_getElem!]
    exact Cost.Cache.Reads.indexed unique n
  rw [look,table]
  cases present : findDecl? ds Proc.name n with
  | none =>
    have empty : (SSA.signatures ds).get! "" = #[] := missing ds (fun ⟨d,m,e⟩ => (ok d m).1 e)
    have miss : (SSA.signatures ds).get! n = #[] := by
      apply missing
      rintro ⟨d,m,h⟩
      rw [←h,findDecl?_named unique m] at present; contradiction
    exact ⟨(fun _ t => t),empty.symm,fun _ => miss⟩
  | some d =>
    obtain ⟨m,named⟩ := found present
    refine ⟨(ok d m).2,(signature ds unique m).symm,fun h => ?_⟩
    exact (h named).elim

end ViveProofs.Packages.Codec.Recovery
