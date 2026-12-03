-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Reader

/-!
# The next request of a marked invocation

At an ordinary call site, compare the replies already received with
the lexical script. The request is either a call of the source body
or one of the implicit cleanup operations. In cleanup, its position
counts just those pending duties already settled. Its name and argument
identify the designated operation and its owner's latest value.
-/
namespace Vive.Compiler.Correspondence.Marked.Body
open Core Reference

/-- One source call after the given sequence of replies, reached before
the source has initiated a return or implicit cleanup. -/
inductive Requests (env : Tape) (name : Target) (args : Slots) : Script → List Exchange → Prop where
  | enroll (rest : Requests env name args next tail) : Requests env name args (.enroll mark next) tail
  | request (given : Fits env inputs args) : Requests env name args (.call name inputs next) []
  | call (target : r.name = callee) (given : Fits env inputs r.args)
      (rest : Requests env name args (next r.ok) tail) :
      Requests env name args (.call callee inputs next) (r :: tail)
  | test (answer : Test.value pred env = some bit) (rest : Requests env name args (next bit) calls) :
      Requests env name args (.test pred next) calls

private theorem Evaluates.after (stop : Evaluates env script before exit_)
    (still : Requests env name args script (before ++ rest)) : False := by
  induction stop with
  | stop | phase => cases still
  | enroll _ ih => cases still; apply ih; assumption
  | call _ _ _ ih => cases still; apply ih; assumption
  | test choice _ ih =>
    cases still with
    | test other tail =>
      cases Option.some.inj (choice.symm.trans other)
      exact ih tail

def Due (env : Tape) (name : Target) (args : Slots) (calls : List Exchange) : Exit → Prop
  | .cleanup _ _ pending _ => NextTerminal (pending.map (·.held env)) calls name args
  | .enter _ xs next => Allows env (.request name args) (.enter xs next) calls
  | .unwind _ _ work => Allows env (.request name args) work.protocol calls
  | _ => False

/-- A prepared request belongs to the current source expression or to
the finalizer at the head of its remaining cleanup stack. -/
def Issues (env : Tape) (script : Script) (calls : List Exchange) (name : Target) (args : Slots) :=
  Requests env name args script calls ∨
    ∃ before tail stop, calls = before ++ tail ∧ Evaluates env script before stop ∧ Due env name args tail stop

private theorem issues (seen : Allows env (.request name args) (Script.protocol ports i script) calls) :
    Issues env script calls name args := by
  induction script generalizing i calls with
  | unsupported => cases seen
  | phase => exact .inr ⟨[],calls,_,rfl,.phase,seen⟩
  | enroll mark next ih =>
    rcases ih seen with more | ⟨a,b,x,eq,visit,term⟩
    · exact .inl (.enroll more)
    · exact .inr ⟨a,b,x,eq,.enroll visit,term⟩
  | stop x =>
    cases x with
    | success | output | again => cases seen
    | cleanup _ _ _ _ => exact .inr ⟨[],calls,_,rfl,.stop,seen.nextTerminal⟩
    | enter _ _ _ | unwind _ _ _ => exact .inr ⟨[],calls,_,rfl,.stop,seen⟩
  | test t k ih =>
    cases seen with
    | test choice rest =>
      rcases ih _ rest with next | ⟨_,_,_,eq,evaluated,terminal⟩
      · exact .inl (.test choice next)
      · exact .inr ⟨_,_,_,eq,.test choice evaluated,terminal⟩
  | call target inputs k ih =>
    cases calls with
    | nil =>
      cases seen with
      | request given => exact .inl (.request given)
    | cons r rs =>
      obtain ⟨callee,given,rest⟩ := seen.call_cons
      rcases ih _ rest with next | ⟨before,_,_,eq,evaluated,terminal⟩
      · exact .inl (.call callee given next)
      · exact .inr ⟨r :: before,_,_,congrArg (r :: ·) eq,.call callee given evaluated,terminal⟩

theorem Issues.due (issued : Issues env script (before ++ tail) name args)
    (atExit : Evaluates env script before stop) : Due env name args tail stop := by
  rcases issued with lexical | ⟨_,_,_,eq,seen,next⟩
  · exact (atExit.after lexical).elim
  · obtain ⟨_,rfl,rfl⟩ := atExit.unique seen eq
    exact next

/-- Once the source has selected an error or trap continuation, its
next operation takes the finalizer and owner at the exact position
following all earlier cleanup replies. -/
theorem Issues.terminal (issued : Issues env script (before ++ tail) name args)
    (atExit : Evaluates env script before (.cleanup site why pending mode)) :
    NextTerminal (pending.map (·.held env)) tail name args := issued.due atExit

theorem Issues.unwindRequest (issued : Issues env script (before ++ tail) name args)
    (atExit : Evaluates env script before (.unwind site why work)) :
    ∃ done next, Unwind.Reaches env work done next ∧ Finalized done tail ∧
      name = next.finish.name ∧ args[next.finish.input]! = next.owner :=
  Unwind.requested (issued.due atExit)

theorem Issues.unwinding (issued : Issues env script (before ++ tail) name args)
    (atExit : Evaluates env script before (.unwind site why work))
    (active : work.active env = some owners) : NextTerminal owners tail name args :=
  Unwind.next active (issued.due atExit)

theorem Certificate.issues (cert : Certificate c q scope) (count : args.size = q.decl.args.length)
    (ran : Observes p policy_ oracle q 0 (entrySlots q args) m h trace (.request name actual) n k)
    (included : scope.Includes p := by first | exact Or.inl rfl | exact Or.inr rfl) :
    Issues ⟨entrySlots q args,trace⟩ cert.body.script trace name actual :=
  Body.issues (cert.checked.allows count ran included)

/-- The applicable lexical contract at the current observation. -/
def Procedure.Conforms (p : Procedure) (env : Tape) : Observation → Prop
  | .returned ok slots => Responds env p.script p.ports ok slots
  | .request name args => Issues env p.script env.calls name args

theorem Procedure.conforms (p : Procedure)
    (seen : Allows env point (p.script.protocol p.ports 0) env.calls) : p.Conforms env point := by
  cases point with
  | returned => exact responds seen
  | request => exact issues seen

theorem Certificate.conforms (cert : Certificate c q scope) (count : args.size = q.decl.args.length)
    (ran : Observes p policy_ oracle q 0 (entrySlots q args) m h trace point n k)
    (included : scope.Includes p := by first | exact Or.inl rfl | exact Or.inr rfl) :
    cert.body.Conforms ⟨entrySlots q args,trace⟩ point := by
  cases point with
  | returned => exact cert.responds count ran included
  | request => exact cert.issues count ran included

end Vive.Compiler.Correspondence.Marked.Body
