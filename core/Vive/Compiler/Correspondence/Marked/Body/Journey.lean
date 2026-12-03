-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Enrollment
import Vive.Compiler.Correspondence.Marked.Body.Visits

/-!
# Replies and enrolled owners in execution order

A journey records every marked installation at its lexical site
among the direct replies of the caller. Every completed visit of a
loop contributes its own events. The final event prefix ends at the
chosen source exit, before its implicit cleanup.
-/
namespace Vive.Compiler.Correspondence.Marked.Body
open Core Reference

@[simp] theorem actions_append (xs ys : List Event) : actions (xs ++ ys) = actions xs ++ actions ys := List.filterMap_append

inductive VisitsOf (body : Script) : Slots → List Exchange → Slots → List Exchange → List Event → Prop where
  | nil : VisitsOf body slots calls slots calls []
  | cons (reached : Recorded ⟨slots,before ++ tail⟩ body events (.again values)) (used : actions events = before)
      (assigned : Fits ⟨slots,before ++ tail⟩ values next) (later : VisitsOf body next tail last rest following) :
      VisitsOf body slots (before ++ tail) last rest (events ++ following)

theorem VisitsOf.history (v : VisitsOf body slots calls last rest es) : actions es ++ rest = calls := by
  induction v with
  | nil => rfl
  | cons _ used _ _ ih => rw [actions_append,List.append_assoc,ih,used]

private theorem visitsOf (pass : Passages (Script.protocol ports 0 body) slots calls last rest) :
    ∃ events, VisitsOf body slots calls last rest events := by
  induction pass with
  | nil => exact ⟨[],.nil⟩
  | cons seen assign _ ih =>
    obtain ⟨_,before,used⟩ := (reached seen).records
    obtain ⟨_,after_⟩ := ih
    exact ⟨_,.cons before used assign after_⟩

structure Conclusion where
  tape : Tape
  ports : Ports
  exit_ : Exit
  suffix : List Exchange

def Conclusion.Settled (final : Conclusion) (ok : Bool) (out : Slots) :=
  Disposition final.tape final.ports final.suffix ok out final.exit_

inductive Journey : Tape → Ports → Script → List Exchange → List Event → Conclusion → Prop where
  | stop : Journey env ports (.stop e grants) calls [] ⟨env,ports,e,calls⟩
  | enroll (more : Journey env ports next calls events end_) :
      Journey env ports (.enroll mark next) calls (.adopted (mark.receipt env)::events) end_
  | call (target : reply.name = name) (args : Fits env inputs reply.args)
      (more : Journey env ports (next reply.ok) tail events end_) :
      Journey env ports (.call name inputs next) (reply :: tail) (.reply reply :: events) end_
  | test {t : Test} (value : t.value env = some bit) (more : Journey env ports (next bit) calls events end_) :
      Journey env ports (.test t next) calls events end_
  | phase {xs : SavedInputs} (entry : Saved env xs.values layout slots)
      (visits : VisitsOf (round layout) slots calls last rest before)
      (final : Journey ⟨last,rest⟩ p (round layout) rest events end_) :
      Journey env ports (.phase p site xs round) calls (before++events) end_

theorem Journey.history (j : Journey env ports script calls events done) : actions events ++ done.suffix = calls := by
  induction j with
  | stop => rfl
  | enroll _ ih | test _ _ ih => exact ih
  | call _ _ _ ih => exact congrArg (List.cons _) ih
  | phase _ visits _ ih => rw [actions_append,List.append_assoc,ih,visits.history]

def Accounted (env : Tape) (ports : Ports) (body : Script) (calls : List Exchange) (ok : Bool) (out : Slots) :=
  ∃ events final, Journey env ports body calls events final ∧ final.Settled ok out

theorem accounted {script : Script} (ret : Accepts env ok out (script.protocol ports i) trace)
    (before : env.calls.drop i = trace) : Accounted env ports script trace ok out := by
  induction script generalizing env ports i trace with
  | unsupported => cases ret
  | stop => exact ⟨[],_,.stop,disposition ret before⟩
  | enroll mark next ih =>
    obtain ⟨_,_,more,done⟩ := ih ret before
    exact ⟨_,_,.enroll more,done⟩
  | test t next ih =>
    cases ret with
    | test choice tail =>
      obtain ⟨_,_,more,done⟩ := ih _ tail before
      exact ⟨_,_,.test choice more,done⟩
  | call name args next ih =>
    cases ret with
    | call n a tail =>
      obtain ⟨_,_,more,done⟩ := ih _ tail (by simpa using congrArg List.tail before)
      exact ⟨_,_,.call n a more,done⟩
  | phase _ _ _ _ ih =>
    cases ret with
    | enter stored visits tail =>
      obtain ⟨_,earlier⟩ := visitsOf visits
      obtain ⟨_,_,more,done⟩ := ih _ tail rfl
      exact ⟨_,_,.phase stored earlier more,done⟩

end Vive.Compiler.Correspondence.Marked.Body
