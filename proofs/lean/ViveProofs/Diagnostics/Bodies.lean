-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Dispatch
import ViveProofs.Diagnostics.Preparation
import ViveProofs.Diagnostics.Resolution

/-! VC-018. The first rejected body and the phase that issued its
    diagnostic. The compiler resolves all bodies to establish which
    callees can refuse, then admits them in declaration order. -/
namespace ViveProofs.Diagnostics.Bodies
open Vive.Core Check Admission

inductive Stage where
  | dispatch
  | patterns
  | operands
  | resolve

/-- Each later phase consumes exactly the outputs of the earlier ones. -/
inductive Failure (p : Program) (scope : CallScope) (methods : MethodTable) (d : Proc) : Stage → String → Prop where
  | dispatch (bad : Check.dispatch scope d = .error msg) : Failure p scope methods d .dispatch msg
  | patterns (sent : Check.dispatch scope d = .ok q) (bad : matchCalls p.records scope q = .error msg) :
    Failure p scope methods d .patterns msg
  | operands (sent : Check.dispatch scope d = .ok q) (bound : matchCalls p.records scope q = .ok (worker,names))
    (bad : Preparation.Failure p scope methods worker names msg) : Failure p scope methods d .operands msg
  | resolve (sent : Check.dispatch scope d = .ok q) (bound : matchCalls p.records scope q = .ok (worker,names))
    (ready : Elaboration.prepare p scope methods worker names = .ok prep)
    (bad : Resolution.At (resolution p scope (scope.apply prep)) pc line built why msg) : Failure p scope methods d .resolve msg

theorem resolve_error_iff (d : Proc) :
    resolveBody p scope methods d = .error msg ↔
      (d.nativeLeaf.isSome || d.isMethod) = false ∧ ∃ phase, Failure p scope methods d phase msg := by
  unfold resolveBody withOperands finishFrame
  cases d.nativeLeaf.isSome || d.isMethod with
  | true =>
    simp only [if_true,reduceCtorEq,false_and,iff_false]
    repeat' first | split | (simp [pure,Except.pure,bind,Except.bind])
  | false =>
    simp only [Bool.false_eq_true,if_false,true_and,pure_bind]
    constructor
    · intro bad
      cases sent : Check.dispatch scope d with
      | error why =>
        simp [sent,bind,Except.bind] at bad
        exact ⟨_,.dispatch (by rwa [bad] at sent)⟩
      | ok q =>
        simp only [sent,bind,Except.bind] at bad
        cases bound : matchCalls p.records scope q with
        | error why =>
          simp [bound] at bad
          exact ⟨_,.patterns sent (by rwa [bad] at bound)⟩
        | ok worker =>
          obtain ⟨d',names⟩ := worker
          simp only [bound] at bad
          cases ready : Elaboration.prepare p scope methods d' names with
          | error why =>
            simp [ready] at bad
            exact ⟨_,.operands sent bound (Preparation.error_iff.mp (by rwa [bad] at ready))⟩
          | ok prep =>
            cases read_ : (resolution p scope (scope.apply prep)).code <;> simp [ready,read_,pure,Except.pure] at bad
            rw [bad] at read_
            obtain ⟨_,_,_,_,cause⟩ := (Resolution.error_iff _).mp read_
            exact ⟨_,.resolve sent bound ready cause⟩
    · rintro ⟨stage,err⟩
      cases err with
      | dispatch bad => simp [bad,bind,Except.bind]
      | patterns sent bad => simp [sent,bad,bind,Except.bind]
      | operands sent bound bad => simp [sent,bound,Preparation.error_iff.mpr bad,bind,Except.bind]
      | resolve sent bound ready bad =>
        have err := (Resolution.error_iff _).mpr ⟨_,_,_,_,bad⟩
        simp [sent,bound,ready,err,bind,Except.bind]

/-- Inspect the resolved procedure using its batch's actual plan and
    quiet-callee set, including all declarations that follow it. -/
def inspect (batch : Admission.Bodies) (scope : CallScope) (methods : MethodTable)
    (excluded : Std.HashSet String) (d : Proc) :=
  batch.inspect excluded ((resolveBody batch.program scope methods d).map (Body.elaborate batch.callees batch.withoutErr))

private theorem compose (xs : List α) (f : α → β) (g : β → Result γ) :
    (xs.map f).mapM g = xs.mapM (fun x => g (f x)) := by
  induction xs <;> simp [*]

/-- With memoization disabled, the first diagnostic comes from the
    first failing procedure in the declared order. -/
theorem error_iff (p : Program) (locals : List Proc) (scope : ProcedureScope) (methods : MethodTable) (imports : Imports) :
    let batch := prepareBodies p locals scope methods imports
    batch.check locals none excluded = .error msg ↔ ∃ i, FirstError (inspect batch (localCalls p locals scope methods imports) methods excluded) locals i msg := by
  dsimp only
  rw [←list_error_iff]
  let batch := prepareBodies p locals scope methods imports
  have rows : batch.resolved.mapM (batch.inspect excluded) = locals.mapM (inspect batch (localCalls p locals scope methods imports) methods excluded) := by
    change ((locals.map (resolveBody _ _ _)).map _).mapM _ = _
    simp only [compose]
    rfl
  change batch.check locals none excluded = _ ↔ locals.mapM _ = _
  simp only [Admission.Bodies.check,rows]
  cases locals.mapM (inspect batch (localCalls p locals scope methods imports) methods excluded) <;> simp [bind,Except.bind,pure,Except.pure]

theorem inspect_error_iff (batch : Admission.Bodies) (scope : CallScope) (methods : MethodTable)
    (excluded : Std.HashSet String) (d : Proc) :
    inspect batch scope methods excluded d = .error msg ↔
      resolveBody batch.program scope methods d = .error msg ∨
        ∃ raw, resolveBody batch.program scope methods d = .ok raw ∧
          let ready := raw.elaborate batch.callees batch.withoutErr
          (ready.decl.nativeLeaf.isSome || ready.decl.isMethod) = false ∧
          Check.flow batch.program ready.input ready.code batch.withoutErr (batch.plan ready) = .error msg := by
  unfold inspect Admission.Bodies.inspect
  cases resolveBody batch.program scope methods d with
  | error why => simp [bind,Except.bind,Except.map]
  | ok raw =>
    simp only [Except.map,bind,Except.bind,reduceCtorEq,false_or,Except.ok.injEq,exists_eq_left']
    let ready := raw.elaborate batch.callees batch.withoutErr
    simp only [Admission.Bodies.admit]
    cases leaf : ready.decl.nativeLeaf.isSome || ready.decl.isMethod
    · cases hit : Check.flow batch.program ready.input ready.code batch.withoutErr (batch.plan ready) <;>
        simp [ready,leaf,hit,bind,Except.bind,pure,Except.pure]
    · simp [ready,leaf,bind,Except.bind,pure,Except.pure]

end ViveProofs.Diagnostics.Bodies
