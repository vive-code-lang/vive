-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Workers
import ViveProofs.Diagnostics.Clone.Worker

/-! Selection and restoration of visibility after generic rechecking
    keep each worker's code, complete body array and source identity. -/
namespace ViveProofs.Diagnostics.Sites
open Vive.Core

structure Identity (before after : CheckedProc) : Prop where
  graph : after.graph = before.graph
  body : after.decl.body = before.decl.body
  name : after.decl.name = before.decl.name
  header : Clone.Header before.decl after.decl

theorem Identity.code (id_ : Identity p q) : q.code = p.code := by rw [CheckedProc.code,id_.graph];rfl

def Retains (input selected : List CheckedProc) := ∀ q ∈ selected, ∃ p ∈ input, Identity p q

private theorem identity (origin : KeyLower.Rescoped p q) : Identity p q := by
  induction origin with
  | same => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | hide _ ih => exact ⟨ih.graph,ih.body,ih.name,ih.header⟩

theorem pruned {image : KeyLower.ConcreteImage} (made : image.prune checked root extras = .ok result) :
    Retains checked.procs result.procs := by
  intro q hit
  obtain ⟨p,mem,origin⟩ := (image.prune_workers made).worker hit
  exact ⟨p,mem,identity origin⟩

end ViveProofs.Diagnostics.Sites
