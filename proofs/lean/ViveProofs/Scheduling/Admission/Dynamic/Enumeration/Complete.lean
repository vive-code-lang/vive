-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Enumeration.Program

namespace ViveProofs.Scheduling.Admission.Dynamic.Enumeration
open Vive.Core Reference

open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open ViveProofs.Expressions
open Interleaving
variable {α : Type} [Origin α] {src : Result α} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program)
open Dynamic.History (Supplied pack votes)

open Dynamic.History (marker packed)

variable (seen_ : collect src name pol xs m fuel = some rows)
include seen_

theorem checked : Inventory (probe src name pol xs m fuel) [] rows := inventory seen_

/-- Exact enumeration of all terminating vote lists, including
    branches that read different numbers of choices. -/
theorem listed : (bits,v,n) ∈ rows ↔ Supplied src name pol xs m bits v n := by
  have valid := checked seen_
  constructor
  · intro found; exact witnessed (valid.hits found)
  · intro r
    obtain ⟨pre,tail,eq,⟨w,s⟩,mem⟩ := compact.mp valid.cover (pack bits marker)
    have h := witnessed (valid.hits mem)
    obtain ⟨rfl,rfl,rfl⟩ := unique (History.supplies_iff.mp r) (choice_iff.mpr ⟨pre,eq,h⟩)
    rwa [packed eq]

theorem all : ∀ b, Terminates src name pol xs m b :=
  settled_iff.mpr ((checked seen_).cover.mono fun _ ⟨⟨_,_⟩,h⟩ => ⟨_,_,(listed seen_).mp h⟩)

theorem outcomes : (v,n) ∈ rows.map Prod.snd ↔ Produces src name pol xs m v n := by
  constructor
  · rintro mem
    obtain ⟨⟨xs,y⟩,found,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,_,History.supplies_iff.mp ((listed seen_).mp found)⟩
  · rintro ⟨_,_,prod⟩
    obtain ⟨choices,_,s⟩ := choice_iff.mp prod
    exact List.mem_map.mpr ⟨_,(listed seen_).mpr s,rfl⟩

omit seen_ in
/-- A source-only enumeration succeeds at some finite budget
    exactly when every infinite choice stream terminates. -/
theorem complete_iff : Complete src name pol xs m ↔ ∀ b, Terminates src name pol xs m b := by
  constructor
  · rintro ⟨_,_,run⟩; exact all run
  · intro every
    have tree := (settled_iff.mp every).mono (fun _ s => s.stable)
    obtain ⟨k,ok⟩ := ample tree
    exact ⟨k,Option.isSome_iff_exists.mp (ok k (Nat.le_refl _) k (Nat.le_refl _))⟩

end ViveProofs.Scheduling.Admission.Dynamic.Enumeration
