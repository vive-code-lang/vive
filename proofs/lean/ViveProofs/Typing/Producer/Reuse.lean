-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Preparation.Calls
import ViveProofs.Typing.Producer.Selection

/-! Lexical reuse preserves every visited procedure intact. The
    worker inventory is closed under each direct call since every
    instruction was reachable and methods were excluded. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing KeyLower
open Packages.Instances (Workers)

private theorem method_absent (ok : reusableBody p b) (site : Mentions b.code n) : p.methods.lookup n = none := by
  obtain ⟨pc,ts,args,ws,y,no,hit⟩ := site
  exact reusable_call ok hit

private theorem invoked (impl : body b) (all_ : b.allReachable = .ok true) (site : Mentions b.code n) :
    ∃ ts, b.Invokes n ts := by
  have local_ : b.LocalBody := by simpa [body,CheckedProc.LocalBody] using impl
  obtain ⟨_,entire⟩ := ((CheckedProc.allReachable_iff _).mp all_).resolve_right fun not_ => not_.1 local_
  obtain ⟨pc,ts,args,ws,y,no,hit⟩ := site
  exact ⟨ts,.inl ⟨local_,pc,_,_,_,_,(entire pc).mpr (Array.getElem?_eq_some_iff.mp hit).1,hit⟩⟩

theorem reused_source (published : Published p) (ran : sourceGraph? p all = .ok (some graph))
    (workers : Workers graph roots) (mem : b ∈ graph.procs) (impl : body b) : WorkerSource graph b := by
  obtain ⟨unchanged,_,_,old⟩ := sourceGraphWith_results ran
  have method : graph.methods = p.methods := by rw [unchanged]
  obtain ⟨lookup,kept⟩ := Packages.WorkerLookup.reused ran
  have selected : Selection p graph :=
    ⟨by rw [unchanged],method,fun d h => ⟨d,kept d h,rfl⟩⟩
  refine selected.source published mem impl (fun n site => ?_)
  obtain ⟨ok,entire⟩ := old b mem
  obtain ⟨ts,inv⟩ := invoked impl entire site
  have noMethod : graph.methods.lookup n = none := method ▸ method_absent ok site
  obtain ⟨d,hit⟩ := Packages.Preparation.retained_call workers (lookup b mem) inv noMethod
  exact ⟨by rw [hit]; rfl,by simp [noMethod]⟩

theorem reused_inferred (published : Published p) (ran : sourceGraph? p all = .ok (some graph))
    (workers : Workers graph roots) (mem : b ∈ graph.procs) (impl : body b) (form : FormedBody graph b plan) :
    Inferred (env graph b.decl plan) b := (reused_source published ran workers mem impl).inferred form

end ViveProofs.Typing.Producer
