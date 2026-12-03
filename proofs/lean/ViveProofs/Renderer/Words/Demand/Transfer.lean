-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Demand.Policy

/-! The projection applied to actual native storage preserves
    the bits used by the checked instruction. -/
namespace ViveProofs.Renderer.Words.Demand
open Vive.Core

open WordDemand Reference
open Vive.Analysis (Visit)
variable {p : CheckedProc} {bound : StoredWord.Plan p} {mask : Mask} {x y : Arg} {pc dst yes no : Nat}
variable {slots : Slots} {a b : UInt64} {f : Bin}

private theorem wide (i : Nat) : narrow #[] i = false := by simp [narrow]

private theorem unchanged (a : Arg) (v : UInt64) : operand #[] a v = v := by
  cases a <;> simp [operand,stored,wide]

theorem full_frame (s : Slots) : project #[] s = s := by
  have cell (i : Nat) (v : Option Value) : projectCell #[] i v = v := by
    unfold projectCell
    split <;> simp [stored,wide]
  ext i <;> simp [project,cell]

theorem Law.binary (h : Law p bound mask) (hit : p.code[pc]? = some (.step (.bin f dst x y) yes no))
    (visit : Visit (RawStep p policy) start pc slots) (left : readArg slots x = .ok a) (right : readArg slots y = .ok b) :
    stored mask dst (f.eval (operand mask x a) (operand mask y b)) = stored mask dst (f.eval a b) := by
  cases h with
  | full => rw [unchanged,unchanged]
  | demand c =>
    obtain ⟨_,uses,valid⟩ := c.reads_at hit
    exact WordDemand.binary_on_visit bound visit left right uses valid

theorem Law.high (h : Law p bound mask) (hit : p.code[pc]? = some (.step (.bin .mulHi dst x y) yes no))
    (visit : Visit (RawStep p policy) start pc slots) (left : readArg slots x = .ok a) (right : readArg slots y = .ok b) :
    operand mask x a = a ∧ operand mask y b = b := by
  cases h with
  | full => exact ⟨unchanged ..,unchanged ..⟩
  | demand c =>
    obtain ⟨_,uses,valid⟩ := c.reads_at hit
    cases Option.some.inj uses
    exact ⟨operand_on_visit bound visit left (valid (x,.full) (.head _)) True.intro,
      operand_on_visit bound visit right (valid (y,.full) (.tail _ (.head _))) True.intro⟩

/-- Simulate every operation, including writes or refusals that
    replace an already live local. The active mask comes from the
    actual worker and includes the legacy selector. -/
theorem Law.step (h : Law p bound mask) (visit : Visit (RawStep p policy) start pc slots)
    (hit : p.code[pc]? = some (.step op yes no)) (run : runOp policy slots mem op = .ok out) :
    ∃ alt, runOp policy (project mask slots) mem op = .ok alt ∧
      alt.ok = out.ok ∧ alt.mem = out.mem ∧ project mask alt.slots = project mask out.slots := by
  cases h with
  | full => exact ⟨out,by rwa [full_frame],rfl,rfl,rfl⟩
  | demand c => exact c.step_on_visit visit hit run

theorem Law.returned (h : Law p bound mask) (formal : i < p.decl.args.length) :
    (project mask slots)[i]? = slots[i]? := by
  cases h with
  | full => rw [full_frame]
  | demand c => exact c.returned_arg formal

end ViveProofs.Renderer.Words.Demand
