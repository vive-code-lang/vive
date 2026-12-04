-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Scenario
import Vive.Core.Reference.Library.SharedCell.Result
import Vive.Core.Reference.Interleaving.Segments.Script
import Vive.C.Sync.Runtime.Effects

/-! Reuse the standard library’s symbolic one-element buffer and handle representation. Changing the reservation ledger leaves every physical local and saved caller slot represented by the same symbolic field. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells atom share held key)
open Scheduler (World Activation)
open Segments (Clock span)
open Runtime (Installed driver)
open Adapter (Env Payload Fields)

abbrev Sample := SharedCell.Sample
abbrev Obj := Payload Unit Content
abbrev Cursor (p : Core.Checked) := Segments.Cursor p Unit Obj
abbrev Head (p : Core.Checked) := Segments.Head p Unit Obj
abbrev Ref := Segments.ProcRef
abbrev Thread := Scheduler.Task
abbrev Permit := Nat → Activation → Bool
abbrev Host := Runtime.State

variable {p : Core.Checked} {x : Sample}

def Sample.withMem (x : Sample) (m : Memory) : Sample := {x with mem := m}

mutual
  private theorem sameVal (v : Obj) : v.value (SharedCell.parameters (x.withMem m)) = v.value (SharedCell.parameters x) := by
    cases v with
    | word w => cases w <;> rfl
    | atom c => cases c <;> rfl
    | ref p => simp [Payload.value,sameVal p]
    | record f => simp [Payload.value,sameFields f]

  private theorem sameFields (f : Fields Unit Content) : f.values (SharedCell.parameters (x.withMem m)) = f.values (SharedCell.parameters x) := by
    cases f with
    | nil => rfl
    | cons v rest => simp [Fields.values,sameVal v,sameFields rest]
end

private theorem sameField (v : SharedCell.Cell) : (world (x.withMem m)).value v = (world x).value v := by
  cases v with
  | vacant | saved => rfl
  | word w => cases w <;> rfl
  | object obj => exact congrArg some (sameVal (x := x) obj)

@[simp] theorem cells (s : Cells) : (world (x.withMem m)).slots s = (world x).slots s := by
  unfold Core.Reference.Library.Adapter.Env.slots; rw [show (world (x.withMem m)).value = (world x).value from funext (sameField (x := x))]

private theorem saved (s : Segments.Saved p Unit Obj) : s.frame (world (x.withMem m)) = s.frame (world x) := by
  simp [Segments.Saved.frame,Segments.Point.frame]

theorem retained {cur : Cursor p} (at_ : cur.at (world x) a) (mem : Memory) : cur.at (world (x.withMem mem)) a := by
  obtain ⟨banks,s,staged,rfl⟩ := at_
  refine ⟨banks,s,staged,?_⟩
  simp [Segments.Cursor.actual,Segments.Point.frame,saved]


@[noinline] def scan (p : Core.Checked) : Adapter.Reader world p where
  primitive := Adapter.structured? SharedCell.parameters

end Vive.C.Sync.Carried.Typed
