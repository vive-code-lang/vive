-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Retire
import Vive.Compiler.Correspondence.Scheduling.Plan

/-! Compute the scheduler cleanup effects on slots, memory and the
bank identities. Only the retained positions recover a prior stack
after the scheduler kills the materialized rows. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open ValueInputs (bankLayout BankSlot)
open BankLifetime (continued)
variable {a : Activation} {w : World} {q : CheckedProc} {rows : Rows}
variable {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {slots : Slots} {y n pc : Nat}

abbrev Swept := Sweep (List Identity)

private def image (s : Sweep Rows) : Swept := ⟨keys s.rows, s.memory, s.slots⟩

def fallback := key (System.Row.empty 0)
def wipe (k : Identity) := {k with saved := []}
def unkept (xs : List Identity) := xs.map wipe

def restoreKey (orig rows : List Identity) (i : Nat) := rows.set i (orig[i]?.getD fallback)

def flush (orig : List Identity) := Sweep.step (restoreKey orig)

def cleaned (d : Proc) (s : Slots) (m : Memory) (ks : List Identity) :=
  (bankLayout d).foldl (flush ks) ⟨unkept ks,m,s⟩

private theorem cleared : keys (((physical slots rows).map System.Row.kill).toArray) = unkept (keys rows) := by
  rw [←keys_physical slots rows]
  simp [keys,unkept,List.map_map,Function.comp_def,wipe,key,System.Row.kill]

private theorem defaulted (i : Nat) : (keys rows)[i]?.getD fallback = key (rows[i]?.getD (System.Row.empty 0)) := by
  simp only [keys,List.getElem?_map,Array.getElem?_toList]
  cases rows[i]? <;> rfl

private theorem image_step (old : Rows) (s : Sweep Rows) (slot : BankSlot) :
    flush (keys old) (image s) slot = image (Sweep.step (restoreRow old) s slot) := by
  rcases slot with ⟨i, ty, held⟩
  simp only [flush, Sweep.step, image]
  cases held
  · cases ValueInputs.bankType ty <;> rfl
  · simp only [↓reduceIte, restoreKey, restoreRow, keys_set, defaulted, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    rfl

/-- Project the physical bank rows to keys throughout cleanup. -/
theorem cleanup (cfg : Runtime.Service.RunOptions) (a : Activation) (w : World) (y n : Nat) :
    let result := cleaned a.frame.proc.decl a.frame.slots w.memory (keys a.banks)
    ∃ rs, runBank cfg a w .cleanup y n = .ok (.active (continued a y result.slots rs),{w with memory := result.memory}) ∧
      keys rs = result.rows := by
  let rows := ((physical a.frame.slots a.banks).map System.Row.kill).toArray
  let out := Scheduler.sweep a.frame.proc.decl a.banks rows w.memory a.frame.slots
  have projected : cleaned a.frame.proc.decl a.frame.slots w.memory (keys a.banks) = image out := by
    unfold cleaned out Scheduler.sweep ValueInputs.foldBanks
    rw [←cleared (slots := a.frame.slots)]
    exact List.foldl_hom image (l := bankLayout a.frame.proc.decl) (init := ⟨rows, w.memory, a.frame.slots⟩) (image_step a.banks)
  rw [projected]
  exact ⟨out.rows, rfl, rfl⟩

end Vive.Compiler.Optimization.Banks
