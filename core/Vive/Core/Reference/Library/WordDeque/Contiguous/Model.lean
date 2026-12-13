-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Contiguous.Moves
import Vive.Core.Reference.Library.WordDeque.Image.Exchange
import Vive.Core.Reference.Library.WordDeque.Scalar
import Vive.Core.Reference.Library.WordDeque.Arithmetic
import Vive.Core.Reference.Library.WordDeque.Metrics

/-! Six possible paths have different physical destinations.
    The independent result retains the ordered logical sequence
    at a head whose entire run fits below capacity. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Contiguous
open Image.Blocks

open Adapter

inductive Route where | keep | front | back | full | endPack | startPack
  deriving DecidableEq
def Route.all : List Route := [.keep,.front,.back,.full,.endPack,.startPack]
theorem Route.covers (t : Route) : t ∈ all := by cases t <;> decide

def classify (v : Ring α) :=
  if ¬v.wraps then Route.keep else if v.high ≤ free v then .front else if v.low ≤ free v then .back
  else if free v = 0 then .full else if v.low < v.high then .endPack else .startPack

structure Dense (v : Ring α) : Prop where
  high : ¬v.high ≤ free v
  low : ¬v.low ≤ free v
def Holds (v : Ring α) : Route → Prop
  | .keep => ¬v.wraps
  | .front => v.wraps ∧ v.high ≤ free v
  | .back => v.wraps ∧ ¬v.high ≤ free v ∧ v.low ≤ free v
  | .full => v.wraps ∧ Dense v ∧ free v = 0
  | .endPack => v.wraps ∧ Dense v ∧ free v ≠ 0 ∧ v.low < v.high
  | .startPack => v.wraps ∧ Dense v ∧ free v ≠ 0 ∧ ¬v.low < v.high

variable {v : Ring α}

theorem holds (h : classify v = t) : Holds v t := by
  rw [←h]; unfold classify
  split
  · assumption
  · rename_i h
    have w : v.wraps := Classical.byContradiction h
    split
    · exact ⟨w,by assumption⟩
    split
    · exact ⟨w,by assumption,by assumption⟩
    have d : Dense v := ⟨by assumption,by assumption⟩
    split
    · exact ⟨w,d,by assumption⟩
    split <;> exact ⟨w,d,by assumption,by assumption⟩

def dest (v : Ring α) : Route → Nat
  | .keep => v.head | .back => v.low | .endPack => free v | _ => 0

def result (v : Ring α) := v.relocate v.cap (dest v (classify v))

theorem fits (h : v.Valid) (t : Holds v path) :
    headed v.cap (dest v path) ∧ dest v path+v.len ≤ v.cap := by
  have bound := h.bound
  have head_ := h.head_high
  cases path
  · refine ⟨h.head,?_⟩
    change ¬v.high < v.len at t
    change v.head+v.len ≤ v.cap; omega
  all_goals
    have active := (space h t.1).active
    first | (have fit := t.2.2; unfold free at fit; simp [dest,headed,free]; omega) | (simp [dest,headed,free]; omega)

theorem contiguous (h : v.Valid) :
    let out := result v
    out.Valid ∧ out.head+out.len ≤ out.cap ∧ out.items = v.items ∧ out.cap = v.cap := by
  obtain ⟨here,run⟩ := fits h (holds rfl)
  exact ⟨h.relocated (Nat.le_refl _) h.fits here,run,rfl,rfl⟩

def spec (r : Request α) := r.call false .zero (some (result r.deq).owner) (some 0) r.mem 0
abbrev Certificate (p : Checked) (proc : CheckedProc) := ScalarCall false .zero (spec (α:=UInt64)) p proc

end Contiguous

end Vive.Core.Reference.Library.WordDeque
