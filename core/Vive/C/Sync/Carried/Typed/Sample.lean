-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Scenario
import Vive.Core.Reference.Library.SharedCell.Result
import Vive.Core.Reference.Interleaving.Segments.Effects
import Vive.C.Sync.Runtime.Effects

/-! Reuse the standard library’s symbolic one-element buffer and handle representation. Changing the reservation ledger leaves every physical local and saved caller slot represented by the same symbolic field. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells)
open Scheduler (Activation)
open Adapter (Payload)

abbrev Sample := SharedCell.Sample
abbrev Obj := Payload Unit Content
abbrev Cursor (p : Core.Checked) := Segments.Cursor p Unit Obj
abbrev Head (p : Core.Checked) := Segments.Head p Unit Obj
abbrev Ref := Segments.ProcRef
abbrev Thread := Scheduler.Task
abbrev Permit := Nat → Activation → Bool
abbrev Host := Runtime.State

variable {x : Sample}

def Sample.withMem (x : Sample) (m : Memory) : Sample := {x with mem := m}

@[simp] theorem cells (s : Cells) : (world (x.withMem m)).slots s = (world x).slots s := by
  apply congrFun (Segments.slots_eq (e := SharedCell.parameters (x.withMem m)) (f := SharedCell.parameters x) rfl ?_ rfl)
  funext v; cases v <;> rfl

@[noinline] def scan (p : Core.Checked) : Adapter.Reader world p where
  primitive := Adapter.structured? SharedCell.parameters

end Vive.C.Sync.Carried.Typed
