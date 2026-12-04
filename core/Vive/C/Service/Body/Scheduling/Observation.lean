-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Termination
import Vive.C.Service.Body.Scheduling.Checker
import Vive.C.Service.Body.Scheduling.Solo
import Vive.C.Service.Body.Scheduling.Publishing.Result

/-!
# Public observations of a checked native schedule

A successful response is compared after the parsed wrapper publishes
the worker result. A pending outcome requires the entire task to be
quiet with no returned worker. The certificate concerns successful
pthread creation and arbitrary choices between launched workers.
-/
namespace Vive.C.Service.Body.Scheduling


open Runtime.Service (RunOptions)

def matching (main : Wrapper) (expected : Option Response) (s : State) : Bool :=
  match result main.input.slots.length s with
  | some worker => match main.finish worker with
    | .ok done => expected == some done.answer
    | .error _ => false
  | none => expected.isNone && !s.1.stopped

/-- A checker chooses both the scheduling boundary and whether to
    establish sibling separation at every reached prefix. -/
structure Profile where
  granularity : Granularity := .label
  separate : Bool := false
  deriving DecidableEq, Repr

def Profile.fine : Profile := ⟨.effect,true⟩

def Profile.secure (p : Profile) (defs : Definitions) (s : State) :=
  !p.separate || ((Inventory.check s.2 s.1 && guardPeers defs s) &&
    (p.granularity == .label || Publishing.inspect defs s))

def Profile.goal (p : Profile) (defs : Definitions) (main : Wrapper) (expected : Option Response) : Goal :=
  ⟨matching main expected,p.secure defs⟩

theorem Profile.storage {p : Profile} (wanted : p.separate) (safe : p.secure defs s) :
    Inventory.Separated s.2 s.1 ∧ Shield defs s := by
  simp only [secure,wanted,Bool.not_true,Bool.false_or,Bool.and_eq_true] at safe
  exact ⟨Inventory.sound safe.1.1,shield safe.1.2⟩

theorem Profile.checked (ok : Profile.fine.secure defs s) : Publishing.Checked defs s :=
  Publishing.checked (Bool.and_eq_true_iff.mp ok).2

def examine (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (goal : Goal) (fuel : Nat) (g : Granularity) : Option Nat := do
  let a ← defs.start main.input
  search defs cfg true goal fuel [bootAt g a]

def Examined (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (goal : Goal) (budget : Nat) (g : Granularity) :=
  ∃ a, defs.start main.input = some a ∧ Resolves defs cfg true goal budget (bootAt g a)

theorem examined (ok : examine defs cfg main goal fuel g = some budget) : Examined defs cfg main goal budget g := by
  obtain ⟨a,start,ok⟩ := Option.bind_eq_some.mp ok
  exact ⟨a,start,search_ok ok _ (by simp)⟩

def cost (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (expected : Option Response) (fuel : Nat) (profile : Profile := {}) :=
  examine defs cfg main (profile.goal defs main expected) fuel profile.granularity

def Resolved (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (expected : Option Response) (budget : Nat) (profile : Profile := {}) :=
  Examined defs cfg main (profile.goal defs main expected) budget profile.granularity

theorem cost_ok (ok : cost defs cfg main expected fuel profile = some budget) : Resolved defs cfg main expected budget profile :=
  examined ok

def execution (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (ticks : Nat → Nat) (budget : Nat) (g : Granularity := .label) :=
  let machine := session defs ticks g
  machine.walk cfg 0 budget (machine.start main.input)

theorem from_boot (start : defs.start main.input = some a) :
    execution defs cfg main ticks k g = walk defs cfg true ticks 0 k (bootAt g a) := by
  change (session defs ticks g).walk cfg 0 k ((defs.start main.input).map (bootAt g)) = _
  rw [start,seeded]
  rfl

theorem returned (seen : result count s = some worker) : s.1.stopped := by
  rcases s with ⟨task,w⟩
  cases task <;> simp_all [Task.stopped,result]

theorem published (matched : matching main expected s) (seen : result main.input.slots.length s = some worker) :
    ∃ done, main.finish worker = .ok done ∧ expected = some done.answer := by
  simp only [matching,seen] at matched
  cases out : main.finish worker
  · simp [out] at matched
  · exact ⟨_,rfl,by simpa [out] using matched⟩

theorem delivered (matched : matching main (some response) s) :
    ∃ worker done, result main.input.slots.length s = some worker ∧ main.finish worker = .ok done ∧ done.answer = response := by
  cases seen : result main.input.slots.length s
  · simp [matching,seen] at matched
  · obtain ⟨done,ran,eq⟩ := published matched seen
    exact ⟨_,done,rfl,ran,Option.some.inj eq.symm⟩

theorem open_request (matched : matching main none s) : s.1.stopped = false := by
  cases seen : result main.input.slots.length s
  · simpa [matching,seen] using matched
  · obtain ⟨_,_,bad⟩ := published matched seen
    cases bad

theorem Examined.throughout (ok : Examined defs cfg main goal budget g) (ticks : Nat → Nat) (count : Nat) :
    ∃ s, execution defs cfg main ticks count g = some s ∧ Resolves defs cfg true goal budget s := by
  obtain ⟨a,start,ready⟩ := ok
  rw [from_boot start]
  exact ready.walk

theorem Examined.publication (ok : Examined defs cfg main goal budget .effect)
    (safe : Publishing.Protects defs goal) (ticks : Nat → Nat) (count : Nat) :
    ∃ es s, execution defs cfg main ticks count .effect = some s ∧ Publishing.Recorded defs main.input cfg ticks count es s := by
  obtain ⟨a,start,plan⟩ := ok
  obtain ⟨es,s,trace,log⟩ := Publishing.from_entry start plan safe ticks count
  exact ⟨es,s,(from_boot start).trans trace.visited,a,start,trace,log⟩

namespace Resolved

theorem publication (ok : Resolved defs cfg main expected budget .fine) (ticks : Nat → Nat) (count : Nat) :
    ∃ es s, execution defs cfg main ticks count .effect = some s ∧ Publishing.Recorded defs main.input cfg ticks count es s :=
  Examined.publication ok (fun _ h => Profile.checked h) ticks count

/-- All finite schedules stay within the interpreter and the same
    resolution invariant. -/
theorem throughout (ok : Resolved defs cfg main expected budget profile) (ticks : Nat → Nat) (count : Nat) :
    ∃ s, execution defs cfg main ticks count profile.granularity = some s ∧ Resolves defs cfg true (profile.goal defs main expected) budget s :=
  Examined.throughout ok ticks count

theorem protection (ok : Resolved defs cfg main expected budget profile) (require_ : profile.separate)
    (seen : execution defs cfg main ticks k profile.granularity = some s) : Inventory.Separated s.2 s.1 ∧ Shield defs s := by
  obtain ⟨_,hit,plan⟩ := ok.throughout ticks k
  cases Option.some.inj (hit.symm.trans seen)
  exact Profile.storage require_ plan.invariant

theorem separated (ok : Resolved defs cfg main expected budget profile) (require_ : profile.separate)
    (seen : execution defs cfg main ticks k profile.granularity = some s) : Inventory.Separated s.2 s.1 :=
  (ok.protection require_ seen).1

theorem completed (ok : Resolved defs cfg main expected budget profile)
    (got : (session defs ticks profile.granularity).worker cfg main.input k = some worker) :
    ∃ done, main.finish worker = .ok done ∧ expected = some done.answer := by
  obtain ⟨s,hit,plan⟩ := ok.throughout ticks k
  change (execution defs cfg main ticks k profile.granularity).bind _ = _ at got
  rw [hit] at got
  exact published (plan.final (returned got)) got

theorem pending (ok : Resolved defs cfg main none budget profile) (ticks : Nat → Nat) (k : Nat) :
    (session defs ticks profile.granularity).worker cfg main.input k = none := by
  cases hit : (session defs ticks profile.granularity).worker cfg main.input k
  · rfl
  · obtain ⟨_,_,bad⟩ := ok.completed hit
    cases bad

theorem stable (ok : Resolved defs cfg main expected budget profile) (fair : Recurrent ticks) :
    ∃ d s, (Prompt ticks → d ≤ budget) ∧ Quiet defs cfg true s ∧ matching main expected s ∧
      ∀ k, d ≤ k → execution defs cfg main ticks k profile.granularity = some s := by
  obtain ⟨a,ran,ready⟩ := ok
  obtain ⟨d,s,bound,quiet,hit,rest⟩ := ready.settles fair 0
  exact ⟨d,s,bound,quiet,hit,fun k enough => (from_boot ran).trans (rest.at enough)⟩

theorem completes (ok : Resolved defs cfg main (some answer) budget profile) (fair : Recurrent ticks) :
    ∃ d worker done, (Prompt ticks → d ≤ budget) ∧ main.finish worker = .ok done ∧ done.answer = answer ∧
      ∀ k, d ≤ k → (session defs ticks profile.granularity).worker cfg main.input k = some worker := by
  obtain ⟨d,s,le,_,match_,rest⟩ := ok.stable fair
  obtain ⟨worker,done,out,ret,eq⟩ := delivered match_
  refine ⟨d,worker,done,le,ret,eq,fun k enough => ?_⟩
  change (execution defs cfg main ticks k profile.granularity).bind _ = _
  rw [rest k enough]
  exact out

theorem stranded (ok : Resolved defs cfg main none budget profile) (fair : Recurrent ticks) :
    ∃ d s, (Prompt ticks → d ≤ budget) ∧ Quiet defs cfg true s ∧ s.1.stopped = false ∧
      ∀ k, d ≤ k → execution defs cfg main ticks k profile.granularity = some s := by
  obtain ⟨d,s,bound,idle,match_,rest⟩ := ok.stable fair
  exact ⟨d,s,bound,idle,open_request match_,rest⟩

end Resolved

end Vive.C.Service.Body.Scheduling
