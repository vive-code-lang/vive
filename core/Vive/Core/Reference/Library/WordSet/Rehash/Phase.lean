-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Payload
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Finite classes of entry and loop visits. A dense backing
    has a resident at every visited index. Only a compacting
    scan K can encounter a vacancy. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

open Adapter
inductive Kind : Bool → Type
  | stop : Kind d | word : Kind d | gap : Kind false
def Kind.pick : Kind d → Cursor.Pick | .stop => .end_ | .word => .word | .gap => .hole
def classify : (d : Bool) → Cursor d K → Kind d
  | true,x => if x.pick=.end_ then .stop else .word
  | false,x => match x.pick with | .end_ => .stop | .word => .word | .hole => .gap
theorem kind (x : Cursor d K) : (classify d x).pick=x.pick := by
  cases d
  · cases e : x.pick <;> simp [classify,Kind.pick,e]
  · have no := x.no_hole
    cases e : x.pick <;> simp_all [classify,Kind.pick]

variable (K) in
abbrev Entry := Sample (Input.status (K:=K))
variable (K) in
abbrev Point (d : Bool) := Sample (classify (K:=K) d)
theorem known (x : Entry K s) : Facts x.val s := by
  have h := facts x.val; rwa [x.property] at h
theorem picked (x : Point K d k) : x.val.pick=k.pick := (kind x.val).symm.trans (congrArg Kind.pick x.property)
theorem ready (x : Entry K (.move k)) : k.dense → x.val.dense := by
  cases k
  · intro; contradiction
  · intro _; exact of_decide_eq_true ((known x).dense (by decide))
theorem more (x : Entry K s) (h : s.dense) : x.val.t.cap<x.val.cap := by
  apply of_decide_eq_true
  rw [(known x).grows]
  cases s <;> first | rfl | contradiction | (rename_i k; cases k <;> first | rfl | contradiction)

inductive Phase where
  | enter (s : Status)
  | visit (d : Bool) (k : Kind d)
def phases := all.map Phase.enter ++ [.visit false .stop,.visit false .gap,.visit false .word,.visit true .stop,.visit true .word]
theorem includes (k : Phase) : k∈phases := by
  cases k with
  | enter s => exact List.mem_append_left _ (List.mem_map.mpr ⟨s,covers s,rfl⟩)
  | visit d x => cases d <;> cases x <;> simp [phases]
variable (K) in
abbrev Group : Phase → Type | .enter s => Entry K s | .visit d k => Point K d k
def entered (x : Input K) : Sigma (Group K) := ⟨.enter x.status,x,rfl⟩
def visit (x : Cursor d K) : Sigma (Group K) := ⟨.visit d (classify d x),x,rfl⟩

end Vive.Core.Reference.Library.WordSet.Rehash
