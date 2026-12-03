-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Readiness

/-! At an active program counter, the reference machine advances,
    returns, faults explicitly, or has a well-typed provider request.
    A reply to that request resumes the same invocation. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (Inputs)

section
variable {resources : Resources}

/-- The reachable code is in the instruction set of the value machine.
    Calls have a separate transition from direct primitive operations. -/
def machineOp (op : Op) := direct op || (op matches .call ..)

def Sequential (p : Checked) (root : String) (n : Notes) :=
  ∀ {q pc op y z}, Visited p root n q pc → q.code[pc]? = some (.step op y z) → machineOp op

def LocalCalls (p : Checked) (root : String) (n : Notes) :=
  ∀ {q pc name ts xs ws y z target}, Reached p root n q pc → q.code[pc]? = some (.step (.call name ts xs ws) y z) →
    Machine.findProc p name = .ok target → target.decl.nativeLeaf = none

def TextAt (f : Machine.Frame) (m : Memory) :=
  ∀ {op y z}, f.proc.code[f.pc]? = some (.step op y z) → TextRegions f.slots m op

inductive Progress [Resources] (p : Checked) (policy : RunPolicy) (f : Machine.Frame) (ks : List Machine.Continuation)
    (m : Memory) : Prop where
  | step (ran : Machine.advance p policy f ks m = .ok next)
  | request (site : f.proc.code[f.pc]? = some (.step (.call name [] xs ws) y z))
      (prepared : prepareCall f.slots xs ws = .ok (some (values, parents)))
      (found : Machine.findProc p name = .ok target) (native : target.decl.nativeLeaf = some leaf)
      (args : Inputs p.records target.decl values)

def Responds [Resources] (p : Checked) (oracle : Provider.Oracle σ) (m : Memory) (state : σ) :=
  ∀ name target leaf args, Machine.findProc p name = .ok target → target.decl.nativeLeaf = some leaf →
    Inputs p.records target.decl args → ∃ out final, oracle leaf args m state out final

theorem Progress.reply (h : Progress p policy f ks m) (ready : Responds p oracle m host) :
    ∃ next state, Provider.Step p policy oracle f ks m host next state := by
  cases h with
  | step ran => exact ⟨_, _, .ordinary ran⟩
  | request site prep found native args =>
    obtain ⟨_, _, answer⟩ := ready _ _ _ _ found native args
    exact ⟨_, _, .foreign (.dispatch site prep found native answer)⟩

theorem Progress.closed (h : Progress p policy f ks m) (reach : Reached p root n f.proc f.pc) (calls : LocalCalls p root n) :
    ∃ next, Machine.advance p policy f ks m = .ok next := by
  cases h with
  | step ran => exact ⟨_, ran⟩
  | request site _ found native _ =>
    rw [calls reach site found] at native
    contradiction

private theorem primitive (f : Machine.Frame) (fetch : f.proc.code[f.pc]? = some (.step op y z))
    (ran : runOp policy f.slots m op = .ok out) :
    Machine.advance p policy f ks m =
      .ok (.next { f with pc := if out.ok then y else z, slots := out.slots } ks out.mem) := by
  simp only [Machine.advance, fetch]
  split <;> rename_i eq <;> cases eq <;> first | cases ran | simp [ran, bind, Except.bind, pure, Except.pure]

private theorem invoke (f : Machine.Frame) (site : f.proc.code[f.pc]? = some (.step (.call name [] xs ws) y z))
    (st : Realizes (env p f.proc.decl plan) frame_ f.slots)
    (types : HasOperands (env p f.proc.decl plan) (.call name [] xs ws))
    (reads : Reads (env p f.proc.decl plan) frame_ (.call name [] xs ws)) : Progress p policy f ks m := by
  obtain ⟨res, prepared⟩ := st.prepares types reads
  cases res with
  | none =>
    apply Progress.step (next := .next {f with pc := z} ks m)
    simp [Machine.advance, site, prepared, bind, Except.bind, pure, Except.pure]
  | some pair =>
    obtain ⟨values, parents⟩ := pair
    obtain ⟨d, target, app⟩ := types.1
    obtain ⟨callee, found, rfl⟩ := Option.map_eq_some.mp target
    have impl : Machine.findProc p name = .ok callee := by simp only [Machine.findProc, found]
    cases native : callee.decl.nativeLeaf with
    | some leaf => exact .request site prepared impl native (st.arguments app target reads prepared)
    | none =>
      let saved := Machine.Continuation.mk {f with slots := moveArgs f.slots xs} xs parents y z
      apply Progress.step (next := .next (Machine.frame callee values) (saved :: ks) m)
      simp [Machine.advance, site, prepared, impl, native, bind, Except.bind, pure, Except.pure, saved]

private theorem of_isOk (h : (Machine.advance p policy f ks m).isOk) : Progress p policy f ks m := by
  cases ran : Machine.advance p policy f ks m
  · rw [ran] at h; contradiction
  · exact .step ran

/-- Typing determines the fetched instruction and supplies every required
    slot. Native dispatch identifies the exact leaf and its prepared inputs. -/
theorem Active.progress {f : Machine.Frame} (h : Active p root n policy f.proc input f.pc f.slots)
    (typed : WellTyped p root n) (forms : RecordForms p.records) (concrete : Instantiated p root n)
    (instructions : Sequential p root n) (regions : TextAt f m) : Progress p policy f ks m := by
  have reached := h.position.reached
  have sig := (typed.atProc f.proc (Typing.reachable_typed typed reached).1).1.1
  obtain ⟨_, _, instr, fetch, _, local_, _⟩ := site typed reached
  cases local_ with
  | jump => apply of_isOk; simp [Machine.advance, fetch, pure, Except.pure, Except.isOk, Except.toBool]
  | fault => apply of_isOk; simp [Machine.advance, fetch, pure, Except.pure, Except.isOk, Except.toBool]
  | ret _ => cases ks <;> apply of_isOk <;> simp [Machine.advance, fetch, pure, Except.pure, Except.isOk, Except.toBool]
  | step types reads =>
    rcases Bool.or_eq_true_iff.mp (instructions h.position.toVisited fetch) with regular | call_
    · obtain ⟨_, step⟩ := (h.physical.retire _).runs forms sig types reads regular (regions fetch) (policy := policy)
      exact .step (primitive f fetch step)
    · split at call_ <;> try contradiction
      cases concrete h.position.toVisited fetch
      exact invoke f fetch h.physical types reads


end

/-- The active site on any actual prefix can take a reference step or
    issue its declared provider request. The pending request carries
    the actual checked operands after completing window preflight. -/
theorem prefix_progress (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (noFinish : NoPoolFinish p root n) (executes : Sequential p root n)
    (lookup : p.findProc? root = some q) (inputs : Inputs p.records q.decl args)
    (supplied : Provider.Supplies p oracle (Reply p.records))
    (run : Provider.Prefix p policy oracle q args m host f stack mem state) (regions : TextAt f mem) :
    Progress p policy f stack mem := by
  obtain ⟨_, active⟩ := prefix_typed typed dispatch concrete forms tags noFinish lookup inputs supplied run
  exact active.progress typed forms concrete executes regions

def TextAvailable (p : Checked) (policy : RunPolicy) (root : CheckedProc) (args : Slots) (initial : Memory) :=
  ∀ {f stack m}, Provider.Prefix p policy Provider.closed root args initial () f stack m () → TextAt f m

theorem only_exhaustion {initial : Memory}
    (canStep : ∀ {f stack m}, Provider.Prefix p policy Provider.closed root args initial () f stack m () →
      ∃ next, Machine.advance p policy f stack m = .ok next)
    (run : Machine.exec p policy fuel (Machine.frame root args) [] initial = .error message) :
    message = "value execution exhausted its instruction fuel" := by
  have valid : ∀ (fuel : Nat) {f stack m}, Provider.Prefix p policy Provider.closed root args initial () f stack m () →
      Machine.exec p policy fuel f stack m = .error message → message = "value execution exhausted its instruction fuel" := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ err; exact (Except.error.inj err).symm
    | succ fuel ih =>
      intro f stack m reach err
      obtain ⟨next, ran⟩ := canStep reach
      simp only [Machine.exec, ran, bind, Except.bind] at err
      cases next
      · cases err
      · exact ih (reach.next (.ordinary ran)) err
  exact valid fuel .begin run

inductive Outcome (records : List Record) (proc : Proc) : Result (Machine.Stop × Memory) → Prop where
  | exhausted : Outcome records proc (.error "value execution exhausted its instruction fuel")
  | fault : Outcome records proc (.ok (.fault msg, m))
  | returned : Parameters records proc (proc.liveOnExit ok) slots → Outcome records proc (.ok (.returned ok slots, m))

/-- For closed sequential calls, any fuel budget produces an explicit
    fault, a typed ordinary return or the machine's fuel diagnostic. -/
theorem execution {initial : Memory} (typed : WellTyped p root n) (dispatch : Dispatch p root n policy)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (noFinish : NoPoolFinish p root n) (executes : Sequential p root n) (closed : LocalCalls p root n)
    (lookup : p.findProc? root = some q) (inputs : Inputs p.records q.decl args)
    (regions : TextAvailable p policy q args initial) :
    Outcome p.records q.decl (Machine.exec p policy fuel (Machine.frame q args) [] initial) := by
  cases done : Machine.exec p policy fuel (Machine.frame q args) [] initial with
  | ok pair =>
    obtain ⟨result, _⟩ := pair
    cases result
    · exact .returned (exec_typed typed dispatch concrete forms tags noFinish lookup inputs done)
    · exact .fault
  | error msg =>
    have only := only_exhaustion (run := done) (by
      intro f stack m run
      obtain ⟨_, atPC⟩ := prefix_typed typed dispatch concrete forms tags noFinish lookup inputs
        (Provider.closed_supplies _ _) run
      exact (atPC.progress typed forms concrete executes (regions run)).closed atPC.position.reached closed)
    rw [only]
    exact .exhausted

end Vive.Core.Reference.Typed
