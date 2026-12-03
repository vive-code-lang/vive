-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Retire
import Vive.Compiler.Correspondence.Scheduling.Plan

/-! Compute the scheduler cleanup effects on slots, memory and the
bank identities. Only the retained positions recover a prior stack
after the scheduler kills the materialized rows. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Correspondence.Scheduling (bankLayout)
open BankLifetime (continued)
variable {a : Activation} {w : World} {q : CheckedProc} {rows : Rows}
variable {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {slots : Slots} {y n pc : Nat}

abbrev Stamp := Nat × Ty × Bool
private abbrev Working := MProd Rows (MProd Memory Slots)

structure Swept where
  rows : List Identity
  memory : Memory
  slots : Slots

private def image (s : Working) : Swept := ⟨keys s.fst,s.snd.fst,s.snd.snd⟩

def fallback := key (System.Row.empty 0)
def wipe (k : Identity) := {k with saved := []}
def unkept (xs : List Identity) := xs.map wipe

def flush (orig : List Identity) (state : Swept) (slot : Stamp) :=
  let (i,ty,kept) := slot
  if kept then {state with rows := state.rows.set i (orig[i]?.getD fallback)}
  else if ty == Ty.word || ty == Ty.owner then
    let next := state.slots[i]!.elim state.memory (fun v => release v state.memory)
    {state with memory := next,slots := state.slots.set! i none}
  else state

def cleaned (d : Proc) (s : Slots) (m : Memory) (ks : List Identity) :=
  (bankLayout d).foldl (flush ks) ⟨unkept ks,m,s⟩

private theorem cleared : keys (((physical slots rows).map System.Row.kill).toArray) = unkept (keys rows) := by
  rw [←keys_physical slots rows]
  simp [keys,unkept,List.map_map,Function.comp_def,wipe,key,System.Row.kill]

private theorem defaulted (i : Nat) : (keys rows)[i]?.getD fallback = key (rows[i]?.getD (System.Row.empty 0)) := by
  simp only [keys,List.getElem?_map,Array.getElem?_toList]
  cases rows[i]? <;> rfl

def stamp (d : Proc) (slot : Slot × Nat) : Stamp := (slot.2,slot.1.ty,ValueInputs.retained d slot.2)

private theorem matches_fold (d : Proc) (ks : List Identity) (list : List (Slot × Nat)) (state : Working)
    (op : Slot × Nat → Working → Result (ForInStep Working))
    (act : ∀ pair s, ∃ mid, op pair s = .ok (.yield mid) ∧ image mid = flush ks (image s) (stamp d pair)) :
    ∃ t, forIn list state op = .ok t ∧ image t = (list.map (stamp d)).foldl (flush ks) (image state) := by
  induction list generalizing state with
  | nil => exact ⟨state,rfl,rfl⟩
  | cons h xs ih =>
    obtain ⟨_,run,eff⟩ := act h state
    rw [List.forIn_cons,run,List.map_cons,List.foldl_cons,←eff]
    exact ih _

/-- Project each effect of the production loop while it traverses the
declaration in order. Retained positions inherit the original row. -/
theorem cleanup (cfg : Runtime.Service.RunOptions) (a : Activation) (w : World) (y n : Nat) :
    let result := cleaned a.frame.proc.decl a.frame.slots w.memory (keys a.banks)
    ∃ rs, runBank cfg a w .cleanup y n = .ok (.active (continued a y result.slots rs),{w with memory := result.memory}) ∧
      keys rs = result.rows := by
  simp only [runBank,IR.BankOp.model,System.exec,Option.pure_def,if_true]
  generalize step_ : (forIn a.frame.proc.decl.slots.zipIdx _ _ : Result Working) = progress
  let start : Working := ⟨((physical a.frame.slots a.banks).map System.Row.kill).toArray,w.memory,a.frame.slots⟩
  have begin_ : image start = ⟨unkept (keys a.banks),w.memory,a.frame.slots⟩ := by simp only [image,start,cleared]
  have swept : ∃ s, progress = .ok s ∧ image s = cleaned a.frame.proc.decl a.frame.slots w.memory (keys a.banks) := by
    rw [←step_,cleaned,←begin_]
    apply matches_fold
    rintro ⟨slot,i⟩ ⟨rows,mem,vals⟩
    simp only [flush,image,stamp,pure_bind]
    by_cases kept : ValueInputs.retained a.frame.proc.decl i = true
    · simp only [kept,Bool.false_eq_true,↓reduceIte]
      refine ⟨_,rfl,?_⟩
      simp only [keys_set,defaulted,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
      rfl
    simp only [kept,Bool.false_eq_true,↓reduceIte]
    split
    · cases vals[i]! <;> exact ⟨_,rfl,rfl⟩
    · exact ⟨_,rfl,rfl⟩
  obtain ⟨s,finished,exact_⟩ := swept
  rw [finished,←exact_]
  exact ⟨_,rfl,rfl⟩

end Vive.Compiler.Optimization.Banks
