-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow
import ViveProofs.Cost.Worklist

/-! Logical storage at a source visitor invocation. Count slot-state
    cells in all arrival frames still on the worklist and in all saved
    join inputs. Shared frames count once for each reference. Occupancy
    payloads, variable-length lists of parents and allocation overhead
    have their own representation costs. -/
namespace ViveProofs.Cost.Admission

open Vive.Core Check.Flow
open Vive.Analysis.Worklist (Front)
open Worklist (weight)

variable {α : Type}

structure Inputs (c : Config) (rows : Array (Option Check.Live)) : Prop where
  size : rows.size = c.code.size
  saved : ∀ (i : Nat) live, rows[i]? = some (some live) → live.size = c.slots.size ∧ retains c i

def Rows (c : Config) (rows : Tables α) := Inputs c rows.1 ∧ rows.2.size = c.code.size

def retained (c : Config) := (List.range c.code.size).countP (retains c)

def joins (code : Array Instr) :=
  (List.range code.size).countP (fun i => (predecessors code)[i]! > 1)

theorem joins_size (code : Array Instr) : joins code ≤ code.size := by
  unfold joins
  exact Nat.le_trans List.countP_le_length (by simp)

theorem retained_count (p d code slots quiet plan detail) :
    retained (setup p d code slots quiet plan detail) = if detail then code.size else joins code := by
  unfold retained retains
  cases detail <;> simp [setup,joins]

def savedCells (table : Tables α) :=
  weight (fun i => table.1[i]!.elim 0 Array.size) (List.range table.1.size)

def workingCells (f : Front Edge (Tables α)) :=
  savedCells f.state + weight (fun edge => edge.2.live.size) (f.input :: f.rest)

structure Space (sites slots kept : Nat) (table : Tables α) : Prop where
  inputs : table.1.size = sites
  summaries : table.2.size = sites
  saved : savedCells table ≤ kept * slots

structure Workspace (sites slots kept peak : Nat) (history : List (Front Edge (Tables α)))
    (out : Result (Tables α)) : Prop where
  front : ∀ f ∈ history, Space sites slots kept f.state ∧ workingCells f ≤ (kept + peak) * slots
  result : ∀ t, out = .ok t → Space sites slots kept t

private theorem priced {p : Nat → Bool} {cost : Nat → Nat} (xs : List Nat)
    (all : ∀ i ∈ xs, cost i ≤ if p i then budget else 0) :
    weight cost xs ≤ xs.countP p * budget := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨curr,rest⟩ := List.forall_mem_cons.mp all
    cases hit : p i <;> simpa [List.countP_cons,hit,Nat.add_mul,Nat.add_comm] using Nat.add_le_add curr (ih rest)

theorem Rows.space {rows : Tables α} (h : Rows c rows) :
    Space c.code.size c.slots.size (retained c) rows := by
  refine ⟨h.1.size,h.2,?_⟩
  unfold savedCells retained
  rw [←h.1.size]
  apply priced
  intro i hit
  have hi := List.mem_range.mp hit
  rw [getElem!_pos rows.1 i hi]
  cases stored : rows.1[i] with
  | none => simp
  | some s =>
    obtain ⟨size,yes⟩ := h.1.saved i s (by simp [hi,stored])
    simp [yes,size]

theorem Space.cells {f : Front Edge (Tables α)} (h : Space n slots kept f.state)
    (width : ∀ x ∈ f.input :: f.rest, x.2.live.size = slots) (bound : f.rest.length + 1 ≤ peak) :
    workingCells f ≤ (kept + peak) * slots := by
  have queued := Worklist.weight_le (fun edge : Edge => edge.2.live.size) _ (fun x h => Nat.le_of_eq (width x h))
  have s := Nat.mul_le_mul_right slots bound
  rw [workingCells,Nat.add_mul]
  exact Nat.add_le_add h.saved (Nat.le_trans queued s)

end ViveProofs.Cost.Admission
