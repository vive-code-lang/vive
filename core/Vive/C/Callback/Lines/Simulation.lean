-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Image
import Vive.Core.Reference.Library.VisitLines.Walk

/-! Convert a completed source-provider transcript to native observations. The proof asks for agreement only on the actual issued callbacks. It identifies the entire ordered worker history, each change of receiver, and the final result cell. The C assertion on the previous slot is discharged for ordinary refusals and faults. -/
namespace Vive.C.Callback.Lines

open Core.Reference (ByteView Value)
open Core.Reference.Library

def retained : VisitLines.Reply → Option Value
  | .returned v _ => some v
  | .fault _ => none

def report (old : Slot) : VisitLines.Reply → Report
  | .returned _ (some n) => ⟨.success,some n⟩
  | .returned _ none => ⟨.failure,old⟩
  | .fault _ => ⟨.fault,old⟩

abbrev Represent (σ : Type) := Option Value → σ

def event (repr_ : Represent σ) (e : VisitLines.Turn) : Event Pointer σ :=
  ⟨[input e.input],repr_ (some e.receiver),report none e.reply,repr_ (retained e.reply)⟩

def observe (repr_ : Represent σ) (old : Slot) (j : VisitLines.Journal) : Journal Pointer σ :=
  ⟨j.turns.map (event repr_),repr_ (retained j.last),report old j.last⟩

def Matches (op : Operation Pointer σ) (repr_ : Represent σ) (exceptional : Bool) (r : VisitLines.Turn) :=
  op [input r.input] (repr_ (some r.receiver)) = some (report none r.reply,repr_ (retained r.reply)) ∧
    ((report none r.reply).status = .fault → exceptional = true)

variable {op : VisitLines.Operation} {m : Machine Pointer σ} {repr_ : Represent σ}
variable (l : Linked text u sym s t)

def Port.corresponds (l : Port u sym s t) (m : Machine Pointer σ) (repr_ : Represent σ) (j : VisitLines.Journal) :=
  ∀ e ∈ j.turns, Matches (m t.worker) repr_ l.image.signature.exceptional e

abbrev Linked.corresponds (m : Machine Pointer σ) := l.toPort.corresponds m

private theorem Linked.finish (l : Linked text u sym s t) :
    Lines.finish l.image.adapter old sum ctx false ok =
      some ⟨[],ctx,if ok then ⟨.success,some sum⟩ else ⟨.failure,old⟩⟩ := by
  cases ok <;> simp [Lines.finish,l.image.aligned.contract.finish,outcome]

theorem Linked.issued (ran : VisitLines.issue op ctx mem sum parts = .ok journal)
    (ops : l.corresponds m repr_ journal) (old : Slot) :
    chain l.image.adapter m old l.host.sentinel parts sum (repr_ (some ctx)) false = some (observe repr_ old journal) := by
  have c := l.image.aligned.contract
  induction parts generalizing ctx mem sum journal with
  | nil =>
    cases ran
    rw [chain,l.finish]
    rfl
  | cons v tail ih =>
    rw [VisitLines.issue] at ran
    obtain ⟨⟨r,n⟩,_,res⟩ := Core.Result.bind_ok ran
    let turn := VisitLines.Turn.mk v ctx r
    have h : turn ∈ journal.turns := by
      cases r with
      | returned v val =>
        cases val with
        | none => cases res; exact List.mem_cons_self
        | some w =>
          obtain ⟨js,_,eq⟩ := Core.Result.bind_ok res
          cases eq
          exact List.mem_cons_self
      | fault _ => cases res; exact List.mem_cons_self
    obtain ⟨ev,permit⟩ := ops turn h
    change m t.worker [input v] (repr_ (some ctx)) = some (report none r,repr_ (retained r)) at ev
    simp only [chain,submit,Trampoline.enter,l.ready,Bool.and_false,Bool.false_eq_true,↓reduceIte,
      bind,Option.bind,l.image.aligned.target,ev]
    cases r with
    | fault why =>
      cases res
      have enabled := permit rfl
      have caught : l.image.adapter.callback.catchFault = true := c.captured.trans enabled
      have raised : l.image.adapter.raiseFault = true := c.raised.trans enabled
      simp [guard,retained,report,Trampoline.return_,Status.code,caught,Lines.finish,Adapter.finish,raised,observe,event,Journal.add]
    | returned next value =>
      cases value with
      | none =>
        cases res
        simp [guard,retained,report,Trampoline.return_,Status.code,c.copied,Publish.result,Publish.copy,Publish.when,l.finish,observe,event,Journal.add]
      | some w =>
        obtain ⟨js,continued,eq⟩ := Core.Result.bind_ok res
        cases eq
        have later := ih continued (fun t th => ops t (List.mem_cons_of_mem _ th))
        simp [guard,retained,report,Trampoline.return_,Status.code,c.copied,Publish.result,Publish.copy,Publish.when,later,
          observe,event,VisitLines.Journal.before,Journal.add]

theorem Linked.walk (ag : Reads heap d v (VisitLines.contents mem v))
    (ran : VisitLines.walk p policy q fuel ctx v mem = .ok j)
    (ops : l.corresponds m repr_ j) (old : Slot) :
    invoke text u s.worker m heap (repr_ (some ctx)) d old = some (observe repr_ old j) := by
  rw [l.exec ag m]
  exact l.issued ran ops old

end Vive.C.Callback.Lines
