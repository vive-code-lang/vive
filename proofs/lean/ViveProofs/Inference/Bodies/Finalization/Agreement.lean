-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Chart

/-! Equality of the observable charts recovers equality
    at every cell queried during finalization, including
    the cells for unused formal parameters. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open Persistence (signature)

def Common (q : Problem) (row : Inferred) (types_ : Chart) := ∀ σ, Model q.store σ → chart q row σ = types_

theorem Common.determines (h : Common q row c) (m : Model q.store σ) : Agrees q σ (required q row) := by
  intro i hit τ n
  let p := signature q row.work
  have eq := (h τ n).trans (h σ m).symm
  simp only [required,vars,List.mem_append,List.mem_singleton] at hit
  rcases hit with (e|b|a)|ret
  · obtain ⟨⟨k,r⟩,seen,rfl⟩ := List.mem_map.mp e
    have found := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp seen
    have x := congrArg (fun (v : Chart) => v.sites k) eq
    simpa [chart,sites,found] using x
  · obtain ⟨⟨k,r⟩,seen,rfl⟩ := List.mem_map.mp b
    have found := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp seen
    have x := congrArg (fun (v : Chart) => v.bindings k) eq
    simpa [chart,locals,found] using x
  · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp a
    obtain ⟨j,hj,at_⟩ := Array.getElem_of_mem (Array.mem_toList.mp seen)
    have x := congrArg (fun (v : Chart) => v.params[j]?) eq
    simpa [chart,params,at_,hj] using x
  · subst i
    exact congrArg Chart.result eq

theorem common (ok : Parser.Reads (Elaboration.finish row) q f z) : Common q row (visible f) := by
  intro σ m
  exact (observed ((finish_model m row f).mp ⟨z,ok⟩).2).symm

end ViveProofs.Inference.Bodies.Finalization
