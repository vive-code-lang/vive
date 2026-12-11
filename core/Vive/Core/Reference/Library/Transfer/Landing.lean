-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Transfer.Call
import Vive.Core.Reference.Library.Adapter.Landing
import Vive.Core.Reference.Provider.Attempt

/-! Carry the public and private parts of a loop invariant
    across an ordinary segment of a provider-backed run. -/
namespace Vive.Core.Reference.Library.Transfer

open Adapter (Env Template World Reader)
open Provider (Execution Oracle)
variable {I W V : Type} {e : World I W V}

structure Landing (e : World I W V) (p : Checked) (q : CheckedProc) (first last : Point W V) (after : Nat) : Prop where
  reaches : ∀ x, ∃ saved, ∀ {σ : Type} {oracle : Oracle σ} {h stop mem k},
    Execution p (e x).policy oracle (first.at q (e x)) [] ((e x).memory 0) h stop mem k ↔
      Execution p (e x).policy oracle (last.at q ((e x).withSaved saved)) [] ((e x).memory after) h stop mem k

def land? [DecidableEq W] [DecidableEq V] (r : Reader e p) (q : CheckedProc) (first last : Point W V) (after := 0)
    (again := false) : Option (PLift (Landing e p q first last after)) := do
  let path ← r.segment? q first.pc last.pc first.slots 0 again
  if h : path.final = after ∧ Template.Agrees path.out last.slots then
    some ⟨⟨fun x => by
      refine ⟨(e x).slots path.out,?_⟩
      intro σ oracle host stop mem k
      simp only [Point.at]
      rw [←Env.agrees (e x) h.2,←h.1]
      exact path.runs x⟩⟩
  else none

abbrev Finish (e : World I W V) (p : Checked) (q : CheckedProc) (point : Point W V)
    (tag : Bool) (out : Template W V) (m := 0) := Adapter.Completion e p (Adapter.site e q point.pc point.slots) m tag out m

def finish? [DecidableEq W] [DecidableEq V] (r : Reader e p) (q : CheckedProc) (point : Point W V)
    (tag : Bool) (out : Template W V) (m := 0) : Option (Finish e p q point tag out m) := do
  (←r.from? q point.pc point.slots m).finish? tag out m

theorem Finish.output {oracle : Oracle σ} (t : Finish e p q pt tag slots m)
    (ran : Execution p (e x).policy oracle (pt.at q (e x)) [] ((e x).memory m) h stop mem k) :
    ∃ out, stop = .returned tag out ∧ Prefix ((e x).slots slots) out ∧ mem = (e x).memory m ∧ k = h := by
  obtain ⟨out,exec,items⟩ := t.runs x
  obtain ⟨rfl,rfl,rfl⟩ := (Execution.ordinary_iff exec).mp ran
  exact ⟨out,rfl,items,rfl,rfl⟩

end Vive.Core.Reference.Library.Transfer
