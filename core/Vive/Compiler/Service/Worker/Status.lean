-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Answers
import Vive.Compiler.Service.Worker.Trace
import Vive.Compiler.Service.Wrapper.Worker

/-!
# Public response at a fixed budget

A live worker at the end of the requested budget is pending.
A terminal worker reports either a decoded service value or the
native fault exit. Invalid reads and unsupported calls have a
separate failure result.
-/
namespace Vive.Compiler.Service.Worker
open Core
open C.Service (Response Inputs)
open C.Service.Body (Driver)
open Runtime.Service (RunOptions)
open Launch (Domain Continue Build Profiles)
abbrev Answer := Result (Option Response)
def diagnostic := s!"execution has not returned after {fuel} steps"

private def finish (mode : Bool) (q : CheckedProc) : Result Launch.Stock → Answer
  | .ok (.returned stop h b,w) => (Wrapper.expected mode (Launch.encode q (Reference.Scheduler.report stop h b w))).map some
  | .ok _ => .ok none
  | .error why => .error why

def source (g : Checked) (cfg : RunOptions) (mode := true) : Answer :=
  Launch.observeStock g Except.error (finish mode) cfg

def Public (text : Result String) (out : Option Response) (mode := true) : Prop :=
  match out with
  | none => text = .error diagnostic
  | some out => Wrapper.expected mode text = .ok out

private theorem got (ok : finish mode q raw = .ok out) : Public (Launch.report q raw) out mode := by
  cases raw with
  | error why => cases ok
  | ok state =>
    obtain ⟨t,w⟩ := state
    cases t
    case active | joining => cases ok; rfl
    case returned stop h b =>
      change (Wrapper.expected mode (Launch.report q (.ok (.returned stop h b,w)))).map some = .ok out at ok
      cases result : Wrapper.expected mode (Launch.report q (.ok (.returned stop h b,w))) <;>
        simp only [result,Except.map] at ok <;> cases ok
      exact result

theorem public (seen : source g cfg mode = .ok out) : Public (run g cfg) out mode := by
  unfold source Launch.observeStock at seen
  split at seen
  · cases seen
  · rename_i q grants hit
    rw [Launch.reads hit]
    exact got seen

theorem complete (term : Wrapper.completed g cfg = some info) :
    source g cfg mode = (Wrapper.expected mode info.text).map some := by
  unfold source Wrapper.completed Launch.observeStock at *
  split at term
  · contradiction
  · generalize Launch.stock _ _ _ _ = state at *
    unfold Wrapper.completion at term
    split at term
    · cases term; rfl
    · contradiction

/-- The ordinary launch derives its process status from the same
    report, including the distinct fault and pending cases. -/
private def present (mode : Bool) : Answer → Answer
  | .ok (some ⟨_,some report⟩) => .ok (some (.ordinary mode report))
  | answer => answer

private theorem mode_eq : source g cfg mode = present mode (source g cfg true) := by
  unfold source Launch.observeStock
  split
  · rfl
  · generalize Launch.stock _ _ _ _ = raw
    cases raw with
    | error why => rfl
    | ok state =>
      obtain ⟨t,w⟩ := state
      cases t <;> try rfl
      simp only [finish,Wrapper.expected]
      split
      · rename_i text _
        cases C.Service.Report.decode text <;> rfl
      · rfl

abbrev Responses (g : Checked) := Thunk (Launch.Answers (fun cfg => source g cfg true) {})

/-- Run each stock source prefix once for all native targets. -/
def responses (g : Checked) : Responses g := .mk fun _ =>
  Launch.exploreStock Launch.Answers.collect g Except.error (finish true) {}
    (fun _ value _ seen => .leaf value seen)

def Responses.cases (answers : Responses g) (mode : Bool) (s : Domain)
    (done : Continue s (fun cfg => source g cfg mode) f) : Build s f :=
  answers.get.use s fun part answer sub fixed =>
    done part (present mode answer) sub fun cfg hit => mode_eq.trans (congrArg (present mode) (fixed cfg hit))

def publish (main : C.Service.Wrapper) (d : Driver α) (state : Option α) : Answer := do
  let some s := state | throw "C worker reached an unsupported operation, undefined access or missing function"
  let some w := d.result main.input.slots.length s | return none
  return some (← main.finish w).answer

def target (d : Driver α) (p : C.Service.Wrapper) (cfg : RunOptions) (budget : Nat) : Answer :=
  publish p d (d.walk cfg 0 budget (d.start p.input))

theorem received (ok : target d main cfg n = .ok (some result)) :
    ∃ w, d.worker cfg main.input n = some w ∧ (main.finish w).map C.Service.Finished.answer = .ok result := by
  unfold Driver.worker target publish at *
  split at ok <;> try contradiction
  rename_i s ran
  split at ok <;> try contradiction
  rename_i w out
  obtain ⟨f,steps,reply⟩ := Result.bind_ok ok
  cases reply
  exact ⟨w,by rw [ran]; exact out,by rw [steps]; rfl⟩
  all_goals cases ok

theorem waiting (ok : target d main cfg n = .ok none) :
    ∃ state, d.walk cfg 0 n (d.start main.input) = some state ∧ d.result main.input.slots.length state = none := by
  unfold target publish at ok
  split at ok <;> try contradiction
  rename_i s ran
  cases h : d.result main.input.slots.length s with
  | none => exact ⟨s,ran,h⟩
  | some w =>
    simp only [h] at ok
    obtain ⟨_,_,no⟩ := Result.bind_ok ok
    cases no

end Vive.Compiler.Service.Worker
