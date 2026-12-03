-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Cancellation.Registry

/-! Connect the returned token to the provider's actual state change.
    A caller supplies the projection of live atomic cells and the
    contract of each native operation on that projection. -/
namespace Vive.Core.Reference.Library.Cancellation

open Dialogue (Exchange Reported Published emitted visible)

def Faithful (oracle : Provider.Oracle σ) (cells : σ → Registry) :=
  ∀ m h exchange next k event, Reported oracle m h exchange next k →
    Emitted exchange event → Change (cells h) event (cells k)

/-- One source operation corresponds to one linearized provider
    transition. The ABI keeps the ID in each by-value argument. -/
theorem Operation.effect {op : Operation} (cert : op.checked p q) (abi : Provider.Supplies p oracle Published)
    (valid : Faithful oracle cells)
    (run : Provider.Execution p policy oracle (Machine.frame q (op.arguments key)) [] m host stop mem last) :
    ∃ exchange event, Reported oracle m host exchange mem last ∧ Emitted exchange event ∧
      Change (cells host) event (cells last) ∧ Response key op event (visible q.decl.args.length stop) := by
  obtain ⟨_,trace⟩ := run.withLog emitted []
  obtain ⟨event,x,rfl,seen,reply⟩ := Operation.recorded cert abi trace
  have reports := (Operation.realized cert abi trace).replies cert.2.native
  exact ⟨x,event,reports.single,seen,valid _ _ _ _ _ _ reports.single seen,reply⟩

theorem History.append (left : History s xs t) (right : History t ys v) : History s (xs ++ ys) v := by
  induction left with
  | nil => exact right
  | step turn _ ih => exact .step turn (ih right)

private theorem after_request
    (past : History initial (xs ++ .set key :: ys) state) (same : Event.created (some key) ∉ ys)
    (step : Change state event final) (reply : Response key .check event stop) :
    stop = .returned false #[packed key] := by
  cases reply with
  | check =>
    have history := past.append (.step step .nil)
    have v := History.monotone history same
    rw [v]
    rfl

/-- Any surviving clone observes the same request. The history can
    release other clones and manipulate other cells throughout. -/
theorem check_after_request (cert : Operation.check.checked p q) (abi : Provider.Supplies p oracle Published)
    (valid : Faithful oracle cells)
    (past : History initial (xs ++ .set key :: ys) (cells host)) (same : Event.created (some key) ∉ ys)
    (run : Provider.Execution p policy oracle (Machine.frame q #[packed key]) [] m host stop mem last) :
    visible q.decl.args.length stop = .returned false #[packed key] := by
  obtain ⟨_,_,_,_,step,reply⟩ := Operation.effect cert abi valid run
  exact after_request past same step reply

structure Request where
  op : Operation
  key : Key
  stop : Machine.Stop

/-- A series of actual token-wrapper executions in one provider order.
    Different calls may address different handles. -/
inductive Uses (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Memory → σ → List Request → Memory → σ → Prop
  | empty : Uses p policy oracle m host [] m host
  | next {op : Operation} (member : q ∈ p.procs) (valid : op.checked p q)
      (run : Provider.Execution p policy oracle (Machine.frame q (op.arguments key)) [] m host stop mid k)
      (rest : Uses p policy oracle mid k calls mem last) :
      Uses p policy oracle m host (⟨op,key,visible q.decl.args.length stop⟩ :: calls) mem last

inductive Answers : List Request → List Event → Prop
  | empty : Answers [] []
  | next (event : Response key op ev stop) (rest : Answers xs ys) : Answers (⟨op,key,stop⟩::xs) (ev::ys)

theorem Uses.history (path : Uses p policy oracle m host calls mem last)
    (abi : Provider.Supplies p oracle Published) (valid : Faithful oracle cells) :
    ∃ events, Answers calls events ∧ History (cells host) events (cells last) := by
  induction path with
  | empty => exact ⟨[],.empty,.nil⟩
  | next _ ok run _ ih =>
    obtain ⟨_,event,_,_,step,reply⟩ := Operation.effect ok abi valid run
    obtain ⟨tail,positions,moves⟩ := ih
    exact ⟨event::tail,.next reply positions,.step step moves⟩

end Vive.Core.Reference.Library.Cancellation
