-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Unwind

/-!
# The point where the source starts cleanup

Until an ordinary return or a failure, a source body contains calls and
tests. Each response or test selects one continuation. On failure the
point records its cause, the active owners, and the carried error or
trap. The separation theorem splits the actual call history into the
lexical prefix and the suffix of implicit terminals.
-/

namespace Vive.Compiler.Correspondence.Marked.Body
open Core Reference

inductive Cause where
  | acquisition
  | propagation
  | errorReturn
  | guard
  | callTrap
  deriving DecidableEq, Repr

inductive Exit where
  | success (v : Atom)
  | output (values : List Binding)
  | again (values : List Binding)
  | enter (site : Surface.Site) (inputs : SavedInputs) (round : List Placement → Protocol)
  | unwind (site : Surface.Site) (cause : Cause) (work : Unwind)
  | cleanup (site : Surface.Site) (cause : Cause) (pending : List Duty) (mode : Failure Atom)

def Exit.protocol (ports : Ports) (i : Nat) : Exit → Protocol
  | .output values => .returns true values
  | .again values => .again values
  | .enter _ xs next => .enter xs next
  | .success v => .returns true (ports.outputs true v)
  | .unwind _ _ work => work.protocol
  | .cleanup _ _ pending mode => settle ports i pending mode

/-- An incoming retained reference or editable place gives access.
Its owner lives in the caller. The returned grant is carried forward. -/
structure Grant where
  ty : Surface.Ty
  borrowed : Bool
  value : Atom

/-- Control before a source return or cleanup. The conditional branches
are delayed so a run only constructs the continuations it visits. -/
structure Enrollment where
  name : Surface.Token
  ty : Surface.Ty
  duty : Duty
  prior : List Duty

inductive Script where
  | enroll (mark : Enrollment) (next : Script)
  | phase (ports : Ports) (site : Surface.Site) (xs : SavedInputs) (round : List Placement → Script)
  | unsupported (why : String)
  | stop (exit_ : Exit) (grants : Surface.SiteMap Grant := {})
  | call (name : Target) (inputs : List Binding) (next : Bool → Script)
  | test (pred : Test) (next : Bool → Script)

def Script.protocol (ports : Ports) (index : Nat) : Script → Protocol
  | .enroll _ next => next.protocol ports index
  | .phase p _ xs round => .enter xs fun layout => (round layout).protocol p 0
  | .unsupported why => .unsupported why
  | .stop exit_ _ => exit_.protocol ports index
  | .call name inputs next => .call name inputs fun bit => (next bit).protocol ports (index+1)
  | .test pred next => .test pred fun bit => (next bit).protocol ports index

inductive Evaluates (env : Tape) : Script → List Exchange → Exit → Prop where
  | enroll (seen : Evaluates env next calls stop) : Evaluates env (.enroll mark next) calls stop
  | phase : Evaluates env (.phase ports site xs round) [] (.enter site xs fun ps => (round ps).protocol ports 0)
  | stop : Evaluates env (.stop stop grants) [] stop
  | call (target : r.name = name) (given : Fits env inputs r.args)
      (rest : Evaluates env (next r.ok) tail stop) :
      Evaluates env (.call name inputs next) (r :: tail) stop
  | test (answer : Test.value pred env = some bit) (rest : Evaluates env (next bit) trace stop) :
      Evaluates env (.test pred next) trace stop

/-- The direct replies determine the exact place where lexical evaluation
ends. Different paths through the same source cannot interpret an implicit
terminal as an ordinary call on the same history. -/
theorem Evaluates.unique (a : Evaluates env script xs left) (b : Evaluates env script ys right)
    (combined : xs ++ tail = ys ++ rest) : xs = ys ∧ left = right ∧ tail = rest := by
  induction a generalizing ys right with
  | enroll _ ih => cases b; apply ih <;> assumption
  | phase | stop => cases b; exact ⟨rfl, rfl, combined⟩
  | test value _ ih =>
    cases b with
    | test val other =>
      cases Option.some.inj (val.symm.trans value)
      exact ih other combined
  | call _ _ _ ih =>
    cases b with
    | call _ _ next =>
      obtain ⟨rfl, suffix⟩ := List.cons.inj combined
      obtain ⟨rfl, rfl, eq⟩ := ih next suffix
      exact ⟨rfl, rfl, eq⟩

theorem split (seen : Accepts env ok out (Script.protocol ports i script) calls) :
    ∃ before tail exit_, calls = before ++ tail ∧ Evaluates env script before exit_ ∧
      Accepts env ok out (exit_.protocol ports (i + before.length)) tail := by
  induction script generalizing i calls with
  | unsupported => cases seen
  | stop x => exact ⟨[], calls, x, rfl, .stop, seen⟩
  | phase => exact ⟨[],calls,_,rfl,.phase,seen⟩
  | enroll mark next ih =>
    obtain ⟨a,b,x,eq,visit,valid⟩ := ih seen
    exact ⟨a,b,x,eq,.enroll visit,valid⟩
  | test t k ih =>
    cases seen with
    | test choice rest =>
      obtain ⟨before, tail, x, eq, evaluated, valid⟩ := ih _ rest
      exact ⟨before, tail, x, eq, .test choice evaluated, valid⟩
  | call target args k ih =>
    cases calls with
    | nil => cases seen
    | cons r rs =>
      obtain ⟨name, inputs, rest⟩ := seen.call_cons
      obtain ⟨before, tail, x, eq, evaluated, valid⟩ := ih _ rest
      have same : i+1+before.length = i+(r :: before).length := by simp; omega
      rw [same] at valid
      exact ⟨r :: before, tail, x, congrArg (r :: ·) eq, .call name inputs evaluated, valid⟩

/-- For each implicit terminal the concrete argument is the source
binding's current value. The resulting publication is the primary error
folded through the selected policies, or the modeled trap. -/
def Disposition (env : Tape) (ports : Ports) (calls : List Exchange) (ok : Bool) (out : Slots) : Exit → Prop
  | .again _ => False
  | .enter _ xs next => Accepts env ok out (.enter xs next) calls
  | .output values => calls = [] ∧ ok = true ∧ Fits env values out
  | .success value => calls = [] ∧ ok = true ∧ ports.Written true (value.value env) out
  | .unwind _ _ work => ok = false ∧ ∃ owners, work.active env = some owners ∧ Finalized owners calls
  | .cleanup _ _ pending mode =>
    let live := pending.map (·.held env)
    Finalized live calls ∧ ∀ initial, HasError env mode initial → ReadableReplies live calls →
      Published ports ok out (carried live calls initial)

theorem disposition (ok_ : Accepts env ok out (Exit.protocol ports i stop) calls)
    (current : env.calls.drop i = calls) : Disposition env ports calls ok out stop := by
  cases stop with
  | again _ => cases ok_
  | enter _ _ _ => exact ok_
  | output values =>
    cases ok_ with
    | returns written => exact ⟨rfl,rfl,written⟩
  | success atom =>
    cases ok_ with
    | returns same => exact ⟨rfl,rfl,ports.written same⟩
  | unwind _ _ _ => exact Unwind.finalized ok_
  | cleanup site why pending mode =>
    exact ⟨ok_.finalized, fun _ initial readable => publishes ok_ current initial readable⟩

def Responds (env : Tape) (script : Script) (ports : Ports) (ok : Bool) (out : Slots) :=
  ∃ before tail stop, env.calls = before ++ tail ∧
    Evaluates env script before stop ∧ Disposition env ports tail ok out stop

theorem responds (ok_ : Accepts env ok out (Script.protocol ports 0 script) env.calls) :
    Responds env script ports ok out := by
  obtain ⟨before, tail, stop, eq, evaluated, post⟩ := split ok_
  exact ⟨before, tail, stop, eq, evaluated, disposition post (by simp [eq])⟩

theorem Responds.disposition (run : Responds env script ports ok out) (trace : env.calls = before ++ tail)
    (prefix_ : Evaluates env script before stop) : Disposition env ports tail ok out stop := by
  obtain ⟨_, _, _, eq, seen, end_⟩ := run
  obtain ⟨rfl, rfl, rfl⟩ := seen.unique prefix_ (eq.symm.trans trace)
  exact end_

end Vive.Compiler.Correspondence.Marked.Body
