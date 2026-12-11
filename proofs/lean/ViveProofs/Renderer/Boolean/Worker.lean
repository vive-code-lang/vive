-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Body
import ViveProofs.Renderer.Boolean.Computation
import ViveProofs.Renderer.Workers.Ready

/-! The complete worker rule recovers each operand from its
    typed source slot and actual C parameter or local. -/
namespace ViveProofs.Renderer.Boolean
open Vive.Core

open Native Reference Reference.Machine
open ScalarC.Boolean (value Rule source)
open ScalarC.Workers (binding)
open Vive.C.Scalar
open Workers (Ready Aligned Related Progress Distinct)

variable {graph : Checked} {root : String} {notes : Typing.Notes} {q : CheckedProc} {pc : Nat}
variable {w : Worker} {addr : Address} {store : Store} {slots : Slots} {i : Nat}

private theorem bound (src : source w i = some p) :
    ∃ v, binding w i = some v ∧ v.ty = .boolean ∧ v.place = p := by
  unfold source at src
  cases mem : binding w i with
  | none => simp [mem] at src
  | some v =>
    by_cases ty : v.ty = .boolean
    · exact ⟨v,rfl,ty,by simpa [mem,ty,guard] using src⟩
    · simp [mem,guard,ty] at src
      contradiction

private theorem inputs (types : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (hit : q.code[pc]? = some (.step (.scalar dst op) yes no)) (live : Aligned w addr store slots) :
    Inputs (source w) slots (Plain.lookup addr store) dst op := by
  intro i p used get
  obtain ⟨v,loc,ty,home⟩ := bound get
  have need := ((ready.reads types hit).2.1 (.read,i) used).1
  obtain ⟨raw,seen⟩ := ready.supplied i need (live.bound loc)
  obtain ⟨n,physical,size,_,payload⟩ := live.read loc seen
  have eq := payload (by rw [ty]; decide)
  subst raw
  have read_ : readArg slots (.reg i) = .ok (intWord n) := by
    simp [readArg,liveAt,seen,bind,Except.bind,pure,Except.pure]
  have val_ : Eval (Plain.lookup addr store) (.load (.outer p)) .boolean n := by
    simp [Eval,Expr.eval,Plain.lookup,State.enter,State.lookup,←home,physical,ty]
  rw [ty,boolean_fits] at size
  rcases size with rfl | rfl
  · exact ⟨false,read_,val_⟩
  · exact ⟨true,read_,val_⟩

private theorem trace {result : Value} (hit : q.code[pc]? = some (.step (.scalar dst op) yes no))
    (ok : scalarResult slots op = .ok (some result)) :
    advance graph policy ⟨q,pc,slots⟩ [] m = .ok (.next ⟨q,yes,slots.set! dst (some result)⟩ [] m) := by
  simp [advance,hit,runOp,ok,bind,Except.bind,pure,Except.pure]

theorem progress (types : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (rule : Rule w pcs ins block) (hit : q.code[pc]? = some ins) (live : Aligned w addr store slots) :
    Progress graph root notes policy q pc slots m := by
  cases rule with
  | assign form _ _ _ =>
    obtain ⟨b,read_,_⟩ := computes form (inputs types ready hit live)
    refine ⟨_,trace hit read_,ready.next types hit .success ?_⟩
    cases form <;> exact ready.supplied.write

theorem matched (types : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (rule : Rule w pcs ins block) (hit : q.code[pc]? = some ins)
    (fetch : w.fetch (Vive.C.label pc) = some block) (sep : Distinct w addr) (live : Aligned w addr store slots)
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    Related q w pcs addr m out (w.step addr ⟨Vive.C.label pc,store⟩) := by
  simp only [Worker.step,fetch]
  cases rule with
  | @assign op rhs ty dst v yes no form loc same next =>
    obtain ⟨b,read_,answer⟩ := computes form (inputs types ready hit live)
    cases Except.ok.inj (ran.symm.trans (trace hit read_))
    obtain ⟨old,occupant⟩ := live.allocated loc
    rw [←same] at answer
    have effect := Plain.action (yes := Vive.C.label yes) answer occupant
    simp only [effect]
    exact Workers.RelatedBy.next next (live.put sep loc (fits b _) ⟨rfl,fun _ => rfl⟩)

end ViveProofs.Renderer.Boolean
