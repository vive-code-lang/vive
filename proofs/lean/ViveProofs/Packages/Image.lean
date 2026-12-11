-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Occupancy
import Vive.Compiler.Package.Frames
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

theorem cleanup : (reopen q sigs).cleanup = q.cleanup := Cleanup.explicit_rows _

theorem occupancy : (reopen q sigs).occupancy = q.occupancy := Occupancy.unpacked _

theorem unwind : (reopen q sigs).unwind = q.unwind := rfl

theorem unwind_at (pc : Nat) : (reopen q sigs).unwindAt? pc = q.unwindAt? pc := Cleanup.rows_at _ _

theorem occupied : (reopen q sigs).occupied = q.occupied := by
  rw [CheckedProc.occupied,occupancy]
  rfl

theorem occupied_at (pc i : Nat) : (reopen q sigs).occupiedAt pc i = q.occupiedAt pc i := by
  rw [CheckedProc.occupiedAt,occupancy]
  rfl

private theorem mapping : Rebase.Mapping id q (reopen q sigs) := by
  have same : renameCall id = @id Instr := by funext ins; unfold renameCall; split <;> rfl
  refine ⟨?_,?_⟩
  · cases h : q.callSites.toOption <;> simp [declaration,workerDecl,h,List.any_eq_true]
  · simpa only [same,Array.map_id] using allocation q sigs

theorem sites : (reopen q sigs).callSites = q.callSites := by
  rw [(mapping q sigs).sites]
  have name : Rebase.rename id = id := rfl
  cases q.callSites <;> simp [name,Except.map]

theorem flags : localFlags (reopen q sigs) = localFlags q :=
  (mapping q sigs).localFlags_eq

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
