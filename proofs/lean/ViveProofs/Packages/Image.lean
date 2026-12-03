-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Occupancy
import Vive.Compiler.Package.Image
import ViveProofs.Packages.Rebase

/-! VC-012/020. A package body stores its allocated frame and explicit
    cleanup rows. The consumer rebuilds SSA against its own signatures.
    The packed occupancy masks preserve every indexed live-slot fact. -/
namespace ViveProofs.Packages.Image
open Vive.Core Vive.Compiler.Package
open ViveProofs.Typing

def reopen (q : CheckedProc) (sigs : SSA.Signatures) := (Body.pack q).open sigs

variable (q : CheckedProc) (sigs : SSA.Signatures)

theorem declaration : (reopen q sigs).decl = q.decl := rfl

theorem allocation : Allocation.Allocates q.code (reopen q sigs).code := Allocation.built _ _ _ _

theorem unwind : (reopen q sigs).unwind = q.unwind := rfl

private theorem table (c : Cleanup) (pc : Nat) : c.rows[pc]? = c.at? pc := by
  cases c <;> simp [Cleanup.rows,Cleanup.at?]

theorem unwind_at (pc : Nat) : (reopen q sigs).unwindAt? pc = q.unwindAt? pc := table _ _

theorem occupied : (reopen q sigs).occupied = q.occupied := by
  change (q.occupied.map Occupancy.narrow).map Occupancy.mask = _
  rw [Array.map_map]
  exact Array.map_id _

theorem occupied_at (pc i : Nat) : (reopen q sigs).occupiedAt pc i = q.occupiedAt pc i := by
  change ((q.occupancy.map Occupancy.mask).map Occupancy.narrow)[pc]?.any (·.contains i) = _
  rw [Array.getElem?_map,Array.getElem?_map,CheckedProc.occupiedAt]
  cases q.occupancy[pc]? with
  | none => rfl
  | some x => exact Occupancy.mask_contains x i

private theorem same : renameCall id = id := by
  funext ins
  unfold renameCall
  split <;> rfl

private theorem symbol : (renameWorker id sigs q).decl = q.decl := by
  simp [renameWorker]

private theorem graph : (renameWorker id sigs q).graph = (reopen q sigs).graph := by
  unfold renameWorker
  dsimp only
  simp only [same,Array.map_id]
  change SSA.build (renameWorker id sigs q).decl q.code sigs = _
  rw [symbol]
  rfl

private theorem eq_observations {a b : CheckedProc} (code : a.graph = b.graph) (decl : a.decl = b.decl) :
    a.callSites = b.callSites ∧ localFlags a = localFlags b := by
  cases a; cases b; cases code; cases decl; exact ⟨rfl,rfl⟩

theorem sites : (reopen q sigs).callSites = q.callSites := by
  obtain ⟨agree,_⟩ := eq_observations (graph q sigs) (symbol q sigs)
  rw [←agree,Rebase.sites]
  have name : Rebase.rename id = id := rfl
  cases q.callSites <;> simp [name,Except.map]

theorem flags : localFlags (reopen q sigs) = localFlags q := by
  obtain ⟨_,agree⟩ := eq_observations (graph q sigs) (symbol q sigs)
  rw [←agree,Rebase.localFlags_eq]

structure Preserved (before after : CheckedProc) : Prop where
  declaration : after.decl = before.decl
  allocation : Allocation.Allocates before.code after.code
  cleanup : ∀ pc, after.unwindAt? pc = before.unwindAt? pc
  occupied : ∀ pc i, after.occupiedAt pc i = before.occupiedAt pc i
  forgets : after.implicitForgets = before.implicitForgets
  faults : after.excludesExplicitFault = before.excludesExplicitFault
  sites : after.callSites = before.callSites
  flags : localFlags after = localFlags before

theorem roundtrip : Preserved q ((Body.pack q).open sigs) :=
  ⟨rfl,allocation q sigs,unwind_at q sigs,occupied_at q sigs,rfl,rfl,sites q sigs,flags q sigs⟩

end ViveProofs.Packages.Image
