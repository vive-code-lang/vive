-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Selection

/-! Lexical reuse preserves every visited procedure intact. The
    worker inventory is closed under each direct call since every
    instruction was reachable and methods were excluded. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing KeyLower
open Packages.Instances (Workers)

theorem selection_reused (ran : sourceGraph? p all = .ok (some graph)) : Selection p graph := by
  have unchanged := (sourceGraphWith_results ran).1
  obtain ⟨_,kept⟩ := Packages.WorkerLookup.reused ran
  exact ⟨by rw [unchanged],by rw [unchanged],fun d h => ⟨d,kept d h,rfl⟩⟩

theorem reused_source (published : Published p) (ran : sourceGraph? p all = .ok (some graph))
    (workers : Workers graph roots) (mem : b ∈ graph.procs) (impl : body b) : WorkerSource graph b := by
  apply (selection_reused ran).source published _ mem impl
  intro q m local_ n ts site
  have plain : graph.methods.lookup n = none := by
    obtain ⟨_,_,_,_,_,_,fetch⟩ := site
    rw [(selection_reused ran).methods]
    exact reusable_call ((sourceGraph_workers ran).2.2 _ m).2 fetch
  obtain ⟨_,found⟩ := Packages.Preparation.retained_call workers ((Packages.WorkerLookup.reused ran).1 q m) (.inl ⟨local_,site⟩) plain
  exact ⟨plain,Option.isSome_iff_exists.mpr ⟨_,found⟩⟩

theorem reused_inferred (published : Published p) (ran : sourceGraph? p all = .ok (some graph))
    (workers : Workers graph roots) (mem : b ∈ graph.procs) (impl : body b) (form : FormedBody graph b plan) :
    Inferred (env graph b.decl plan) b := (reused_source published ran workers mem impl).inferred form

end ViveProofs.Typing.Producer
