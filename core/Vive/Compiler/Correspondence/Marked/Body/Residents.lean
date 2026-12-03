-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Request

/-!
# Resident loan closure before an owner's finalizer

At a propagation, explicit error or trap, active loans contribute their
residents and any adapters they opened, innermost first. The remaining
duties are the owners. A completed exit consists of the exact nominal
releases followed by the owner's ordinary cleanup protocol. At a
procedure request during cleanup, all loan releases have already run.
-/
namespace Vive.Compiler.Correspondence.Marked.Body
open Core Reference

/-- One actual nominal release per expected live value, in order. -/
inductive Closed (env : Tape) : List Atom → List Exchange → Prop where
  | nil : Closed env [] []
  | cons (release : r.name = .release) (same : r.args[0]! = Atom.value env v)
      (rest : Closed env values tail) : Closed env (v :: values) (r :: tail)

theorem Closed.length (released : Closed env loans calls) : calls.length = loans.length := by
  induction released <;> simp [*]

private def held (env : Tape) (values : List Atom) := values.map (fun v => (Duty.release v).held env)

def State.owners (s : State) (env : Tape) := s.terminals.map (fun d => d.held env)

private theorem State.duties_order (s : State) (env : Tape) :
    s.duties.map (·.held env) = held env s.loans ++ s.owners env := by
  simp [State.duties,held,State.owners,Function.comp_def]

private theorem releaseFirst (order : Finalized (held env loans ++ owners) calls) :
    ∃ ends rest, calls = ends ++ rest ∧ Closed env loans ends ∧ Finalized owners rest := by
  induction loans generalizing calls with
  | nil => exact ⟨[],calls,rfl,.nil,order⟩
  | cons v tail ih =>
    cases order with
    | cons action value rest =>
      obtain ⟨ends,after,rfl,closed,done⟩ := ih rest
      exact ⟨_ :: ends,after,rfl,.cons action value closed,done⟩

private theorem Closed.readable (closed : Closed env loans ends) (later : ReadableReplies owners rest) :
    ReadableReplies (held env loans ++ owners) (ends ++ rest) := by
  induction closed with
  | nil => exact later
  | cons _ _ _ ih =>
    simp only [ReadableReplies,held,List.map_cons,List.cons_append,List.zip_cons_cons,List.forall_mem_cons]
    refine ⟨?_,ih⟩
    simp [Scalar.Readable,Finalizer.output,Duty.held,Duty.release,Payload.get]

private theorem unchanged (v : Atom) (r : Exchange) : nextError code ((Duty.release v).held env,r) = code := by
  cases code <;> cases h : r.ok <;>
    simp [nextError, h, Finalizer.output, Scalar.decode, Duty.held, Duty.release, Payload.get,
      Domain.Contains, Domain.ordered, Domain.natural, choose]

private theorem Closed.carried (closed : Closed env loans ends) :
    Marked.carried (held env loans ++ owners) (ends ++ rest) initial = Marked.carried owners rest initial := by
  induction closed with
  | nil => rfl
  | cons _ _ _ ih => simpa [Marked.carried,held,unchanged] using ih

/-- At a completed exit, every resident and newly opened adapter is
released in lexical order. Terminal policies start from the error or
trap that initiated cleanup. -/
theorem Responds.residentsFirst (s : State) (run : Responds env script ports ok out)
    (prefix_ : env.calls = before ++ tail)
    (exit_ : Evaluates env script before (.cleanup site cause s.duties mode)) :
    ∃ ends rest, tail = ends ++ rest ∧ Closed env s.loans ends ∧ Finalized (s.owners env) rest ∧
      (∀ initial, HasError env mode initial → ReadableReplies (s.owners env) rest →
        Published ports ok out (carried (s.owners env) rest initial)) := by
  have final := run.disposition prefix_ exit_
  simp only [Disposition,s.duties_order] at final
  obtain ⟨ends,rest,rfl,closed,done⟩ := releaseFirst final.1
  exact ⟨_,_,rfl,closed,done,fun initial primary valid => by
    simpa only [closed.carried] using final.2 initial primary (closed.readable valid)⟩

private theorem beforeTerminal (next : NextTerminal (held env loans ++ owners) trace (.procedure name) args) :
    ∃ ends rest, trace = ends ++ rest ∧ Closed env loans ends ∧ NextTerminal owners rest (.procedure name) args := by
  induction loans generalizing trace with
  | nil => exact ⟨[],trace,rfl,.nil,next⟩
  | cons v vs ih =>
    obtain ⟨d,hit,done,called,value⟩ := next
    cases trace with
    | nil => cases hit; contradiction
    | cons r rs =>
      cases done with
      | cons target same tail =>
        obtain ⟨ends,rest,rfl,closed,more⟩ := ih ⟨d,hit,tail,called,value⟩
        exact ⟨r :: ends,rest,rfl,.cons target same closed,more⟩

/-- Preparation of an owner terminal after failure implies that the
intrinsic loan releases have all completed. The next request carries
exactly the owner value at this position of the cleanup stack. -/
theorem Issues.residentsFirst (s : State) (run : Issues env script (before ++ tail) (.procedure name) args)
    (exit_ : Evaluates env script before (.cleanup site cause s.duties mode)) :
    ∃ ends rest, tail = ends ++ rest ∧ Closed env s.loans ends ∧
      NextTerminal (s.owners env) rest (.procedure name) args := by
  have order := run.terminal exit_
  rw [s.duties_order] at order
  exact beforeTerminal order

theorem State.residentOrder (s : State) (args : List Operand) :
    (s.after args).residents.map Resident.key = s.residents.map Resident.key := by
  simp [State.after,Resident.after,Function.comp_def]

/-- Reusing a resident through a call refreshes its value from the
actual reply while preserving its outer/inner position. -/
theorem Resident.afterValue (r : Resident) (args : List Operand)
    (passed : args.find? (·.key == some r.key) = some operand) (hit : env.calls[i]? = some reply) :
    (r.after i args).value.value env = reply.returned[operand.actual.slot]! := by
  simp [after,passed,Atom.value,hit]

/-- Every resident sharing the passed parent adapter tracks the same
restored reference. Its original loan still determines who closes it. -/
theorem Resident.afterAdapter (r : Resident) (args : List Operand)
    (passed : args.find? (·.parent? == some r.parent) = some operand) (hit : env.calls[i]? = some reply) :
    (r.after i args).adapter.value env = reply.returned[operand.actual.slot]! ∧ (r.after i args).opened = r.opened := by
  simp [after,passed,Atom.value,hit]

private theorem Issues.afterReply (seen : Issues env (.call target inputs next) (r :: rs) name args) :
    r.name = target ∧ Fits env inputs r.args ∧ Issues env (next r.ok) rs name args := by
  rcases seen with direct | ⟨before,tail,stop,split,exit_,due⟩
  · cases direct with
    | call h v later => exact ⟨h,v,.inl later⟩
  · cases exit_ with
    | call h v later =>
      obtain ⟨rfl,eq⟩ := List.cons.inj split
      exact ⟨h,v,.inr ⟨_,_,_,eq,later,due⟩⟩

private theorem Issues.current (seen : Issues env (.call target inputs next) [] name args) :
    name = target ∧ Fits env inputs args := by
  rcases seen with direct | ⟨before,tail,stop,split,exit_,_⟩
  · cases direct with
    | request v => exact ⟨rfl,v⟩
  · cases exit_; contradiction

/-- A successful provider that returns a word by reference is followed
immediately by release of that exact reference. The source continuation
uses the projected word of the reply. -/
theorem Issues.copiedWord (seen : Issues env ((ask target operands keep (some slot)).run s k) [r] name args)
    (yes : r.ok = true) (reply : env.calls[s.index]? = some r) :
    r.name = .procedure target ∧ name = .release ∧ args[0]! = r.returned[slot]! := by
  simp only [ask] at seen
  split at seen
  · rcases seen with h | ⟨_,_,_,_,h,_⟩ <;> cases h
  · obtain ⟨callee,_,next⟩ := Issues.afterReply seen
    simp only [yes,if_true,retire,retired,Option.toList_some,List.map_cons,List.map_nil,
      List.cons_append,List.foldr_cons] at next
    obtain ⟨eq,arg⟩ := Issues.current next
    have raw := arg _ (List.mem_cons_self ..)
    exact ⟨callee,eq,by simpa [Atom.value,reply] using raw⟩

end Vive.Compiler.Correspondence.Marked.Body
