-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower
import Vive.Core.Result.Lists
import ViveProofs.Diagnostics.Clone.Worker

/-! Selection and restoration of public names after generic rechecking
    keep each worker's code, complete body array and source identity. -/
namespace ViveProofs.Diagnostics.Sites
open Vive.Core

structure Identity (before after : CheckedProc) : Prop where
  graph : after.graph = before.graph
  body : after.decl.body = before.decl.body
  name : after.decl.name = before.decl.name
  header : Clone.Header before.decl after.decl

theorem Identity.code (id_ : Identity p q) : q.code = p.code := by rw [CheckedProc.code,id_.graph];rfl

private theorem Identity.refl (q : CheckedProc) : Identity q q := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def Retains (input selected : List CheckedProc) := ∀ q ∈ selected, ∃ p ∈ input, Identity p q

private theorem privateNames (names : Std.HashSet String) (known : Retains original workers) :
    Retains original (if names.isEmpty then workers else workers.map fun q =>
      if names.contains q.decl.name then {q with decl := {q.decl with isPrivate := true}} else q) := by
  split
  · exact known
  intro q hit
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨raw,src,eq⟩ := known w mem
  refine ⟨raw,src,?_⟩
  split
  · exact ⟨eq.graph,eq.body,eq.name,eq.header⟩
  · exact eq

private theorem shared (names : List (String × Proc)) (known : Retains original workers) :
    Retains original (workers.map fun q => match names.lookup q.decl.name with
      | some src => {q with decl := ValueInputs.publicScope q.decl src}
      | none => q) := by
  intro q hit
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨raw,src,eq⟩ := known w mem
  refine ⟨raw,src,?_⟩
  split
  · exact ⟨eq.graph,eq.body,eq.name,eq.header⟩
  · exact eq

private theorem member {p : Checked} (done : p.procedure n = .ok q) : q ∈ p.procs := by
  have site : p.findProc? n = some q := by
    unfold Checked.procedure at done
    cases h : p.findProc? n <;> rw [h] at done <;> cases done; rfl
  rw [Checked.findProc?_eq] at site
  exact List.mem_of_find?_eq_some site

theorem pruned {image : KeyLower.ConcreteImage} (made : image.prune src checked root extras = .ok result) :
    Retains checked.procs result.procs := by
  obtain ⟨_,_,made⟩ := Result.bind_ok made
  obtain ⟨procs,resolve,made⟩ := Result.bind_ok made
  have selected : Retains checked.procs procs := by
    intro q hit
    obtain ⟨_,_,run⟩ := Result.mapM_produced resolve hit
    exact ⟨q,member run,Identity.refl q⟩
  have kept := privateNames image.privateNames selected
  cases flag : (src.procs.filter fun proc => !proc.decl.valueInputs.isEmpty).isEmpty <;>
    simp only [flag,Bool.false_eq_true,↓reduceIte,pure_bind] at made <;> cases made
  · exact shared _ kept
  · exact kept

end ViveProofs.Diagnostics.Sites
