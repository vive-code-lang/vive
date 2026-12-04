-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Sequence
import Vive.C.Sync.Lock.Repetition

/-! Check the selected source method’s live return slots and status across the same branches as its emitted transfer method. The comparison covers exactly the method’s public parameter frame. A repeated raw failure must reach the same stack and instruction, so one checked retry suffices for any finite number of lock errors. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells atom share held key)
open Scheduler (World Activation)
open Segments (Clock span)
open Runtime (Installed driver)
open Adapter (Env Payload Fields)
variable {p : Core.Checked} {x : Sample} {r : Role} {d : Decision}

variable {lib : Installed text} {e : Runtime.Choices} {h k : Host}
variable {f : Ref p}

def result (r : Role) (d : Decision) : Head p → Bool
  | .returned ok slots => decide (ok = d.ok ∧ slots.toList.take (outputs r d.ok).size = (outputs r d.ok).toList)
  | _ => false

def Passed (q : Ref p) (r : Role) (d : Decision) (n : Nat) := (route q r (r.calls d n)).any (result r d)

abbrev loop (f : Ref p) (r : Role) := Lock.Repetition.Repeat post (some (start f r).head) r.before (.raw r false)
instance : Decidable (loop f r) := by unfold loop Lock.Repetition.Repeat; infer_instance

def Plan (q : Ref p) (r : Role) :=
  Fresh q ∧ Passed q r .accepted 0 ∧ (r.may .denied → Passed q r .denied 0) ∧
    (r.may .exhausted → Passed q r .exhausted 0) ∧ (r.retry → loop q r)
instance : Decidable (Plan f r) := by unfold Plan; infer_instance

theorem Plan.valid (pl : Plan f r) (ok : Allowed r d n) : Passed f r d n := by
  obtain ⟨_,yes,no,empty,repeated⟩ := pl
  have basic : Passed f r d 0 := by cases d <;> first | exact yes | exact no ok.1 | exact empty ok.1
  rcases ok.2 with rfl|rep
  · exact basic
  · unfold Passed Role.calls at *
    split <;> rename_i h
    · simpa [h] using basic
    · have eq : route f r (r.before ++ List.replicate n (.raw r false) ++ .raw r d.ok :: r.after_ d.ok) =
          route f r (r.before ++ .raw r d.ok :: r.after_ d.ok) := Lock.Repetition.Repeat.absorb (repeated rep) n _
      rw [eq]; simpa [h] using basic

structure Selection (p : Core.Checked) (q : Core.CheckedProc) (name : String) (r : Role) where
  proc : Ref p
  named : proc.val = name
  selected : proc.body = q
  plan : Plan proc r

def select {name : String} (hit : p.findProc? name = some q) (r : Role) : Option (Selection p q name r) := do
  guard (q.decl.args.length == (inputs r).size)
  let proc : Ref p := ⟨name,by simp only [hit,Option.isSome_some]⟩
  if yes : Plan proc r then some ⟨proc,rfl,Option.some.inj (proc.found.symm.trans hit),yes⟩ else none

end Vive.C.Sync.Carried.Typed
