-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallStep
import Vive.Core.Reference.Interleaving.DataStep
import Vive.Core.Reference.Interleaving.Authority.Observation
import Vive.Core.Reference.Refusal

/-! Control steps of the ordinary data machine inside a scheduled task.
    A window refusal stays in the caller. Entering a call pushes a pair
    of continuations that are popped together at the callee's return. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

variable {id : Nat} {p : Checked} {plan : Plan p}

private theorem call {a : Activation} {w : World}
    (stack : Stack plan id w.protocols base q d a.frame.proc a.stack a.saved cursor)
    (point : Point plan id w.protocols d a.frame.proc a.frame.pc a.held cursor)
    (valid : (model id).world w.protocols)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args ws) yes no))
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (task,v)) :
    Steady plan id base q w.protocols task v.protocols cursor := by
  cases frame_call site ran with
  | refused prep => exact ⟨.active stack (point.declined site (by simpa using refusedWindow prep)),rfl⟩
  | entered _ child _ grants =>
    obtain ⟨_,_,_,_,_,enter,fam,pc,park,resume⟩ := point.call valid site (find_proc child)
    cases grants.symm.trans enter
    exact ⟨.active (.call point.member stack fam park resume) pc,rfl⟩

private theorem ret {a : Activation} {w : World}
    (stack : Stack plan id w.protocols base q d a.frame.proc a.stack a.saved cursor)
    (point : Point plan id w.protocols d a.frame.proc a.frame.pc a.held cursor)
    (valid : (model id).world w.protocols)
    (site : a.frame.proc.code[a.frame.pc]? = some (.ret b))
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (task,v)) :
    Steady plan id base q w.protocols task v.protocols cursor := by
  have done_ := point.returns site
  cases frame_return site ran with
  | returned root =>
    rw [root] at stack
    generalize a.saved = saved at stack
    cases stack
    exact ⟨.done done_,rfl⟩
  | @resumed _ _ s _ _ ks saved joined =>
    rw [ks,saved] at stack
    cases stack with
    | call member stack family parked resume =>
      obtain ⟨_,back,next⟩ := resume.rejoin done_ parked family valid member s.tail
      cases joined.symm.trans back
      exact ⟨.active stack next,rfl⟩

theorem allocation {d : Proc} {op : Op} (run : Scheduler.allocation? d (.step op y n) = some (i,no,issue)) :
    n = no ∧ op.canTakeFailure ∧ MayDeny op := by
  obtain ⟨_,_,eq,can⟩ := Scheduler.allocation_refusal run
  cases eq
  have kind := Provider.mayDeny can
  exact ⟨rfl,by cases kind <;> first | rfl | contradiction,kind⟩

theorem plain_no_call (h : plain op) : ∀ name ts args ws, op ≠ .call name ts args ws := by
  rintro _ _ _ _ rfl
  cases h

theorem data_step {f : Machine.Frame}
    (site : f.proc.code[f.pc]? = some (.step op y n)) (ordinary : plain op)
    (ran : Machine.advance p policy f stack mem = .ok next) :
    ∃ out, runOp policy f.slots mem op = .ok out ∧
      next = .next {f with slots := out.slots, pc := if out.ok then y else n} stack out.mem := by
  rw [Machine.advance_primitive site (plain_no_call ordinary)] at ran
  obtain ⟨out,raw,done⟩ := Result.bind_ok ran
  cases done
  exact ⟨out,raw,rfl⟩

private theorem data {a : Activation} {w : World}
    (stack : Stack plan id w.protocols base q d a.frame.proc a.stack a.saved cursor)
    (point : Point plan id w.protocols d a.frame.proc a.frame.pc a.held cursor)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) (ordinary : plain op)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (task,v)) :
    Steady plan id base q w.protocols task v.protocols cursor := by
  cases frame_data site (plain_no_call ordinary) ran with
  | denied get _ =>
    exact ⟨.active stack (point.next (ok := false) site ordinary (.inr (allocation get).2.1)),rfl⟩
  | applied raw _ => exact ⟨.active stack (point.next site ordinary (runOp_outcome raw)),rfl⟩

def serial : Instr → Bool
  | .step .joinStart .. | .step (.protocol ..) .. => false
  | _ => true

theorem advance {a : Activation} {w : World}
    (stack : Stack plan id w.protocols base q d a.frame.proc a.stack a.saved cursor)
    (point : Point plan id w.protocols d a.frame.proc a.frame.pc a.held cursor)
    (valid : (model id).world w.protocols)
    (site : a.frame.proc.code[a.frame.pc]? = some ins) (inside : serial ins)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (task,v)) :
    Steady plan id base q w.protocols task v.protocols cursor := by
  cases ins with
  | ret => exact ret stack point valid site ran
  | step op y n =>
    by_cases simple : plain op
    · exact data stack point site simple ran
    unfold plain at simple
    split at simple <;> first | contradiction | exact call stack point valid site ran
  | fault | jump =>
    simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
    cases ran
    first
    | exact ⟨.active stack (point.jump site),rfl⟩
    | exact ⟨.fault (fun aware => stack.unwind aware valid (point.faulted site aware)),rfl⟩

end Vive.Core.Reference.Interleaving.Authority
