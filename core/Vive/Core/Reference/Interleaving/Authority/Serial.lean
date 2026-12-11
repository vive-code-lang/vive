-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.DataStep
import Vive.Core.Reference.Interleaving.Authority.Observation
import Vive.Core.Reference.Refusal
import Vive.Core.Reference.InstructionStep
import Vive.Core.Reference.Interleaving.Running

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
  simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,
    pure,Except.pure,bind,Except.bind] at ran
  cases prepared : prepareCall a.frame.slots args ws <;> simp only [prepared] at ran
  · contradiction
  rename_i preparedArgs
  cases preparedArgs with
  | none =>
    have ws' := refusedWindow prepared
    have nonempty : ws.isEmpty = false := by simpa using ws'
    simp only [nonempty,Bool.not_false,beq_self_eq_true,Bool.and_self,↓reduceIte] at ran
    cases ran
    exact ⟨.active stack (point.declined site (by simpa using ws')),rfl⟩
  | some pair =>
    obtain ⟨values,parents⟩ := pair
    cases resolved : Machine.findProc p name <;> simp only [resolved] at ran
    · contradiction
    rename_i callee
    cases leaf : callee.decl.nativeLeaf.isSome <;>
      simp only [leaf,Bool.false_eq_true,↓reduceIte,List.length_cons,Machine.frame] at ran
    · obtain ⟨pass,keep,_,_,_,enter,fam,pc,park,resume⟩ := point.call valid site (find_proc resolved)
      simp only [show (a.stack.length + 1 == a.stack.length) = false by simp,
        Bool.and_false,Bool.false_eq_true,↓reduceIte,enter,Scheduler.privateBanks] at ran
      cases ran
      exact ⟨.active (.call point.member stack fam park resume) pc,rfl⟩
    · contradiction

private theorem ret {a : Activation} {w : World}
    (stack : Stack plan id w.protocols base q d a.frame.proc a.stack a.saved cursor)
    (point : Point plan id w.protocols d a.frame.proc a.frame.pc a.held cursor)
    (valid : (model id).world w.protocols)
    (site : a.frame.proc.code[a.frame.pc]? = some (.ret b))
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (task,v)) :
    Steady plan id base q w.protocols task v.protocols cursor := by
  have done_ := point.returns site
  simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,
    pure,Except.pure,bind,Except.bind] at ran
  rcases a with ⟨⟨f,pc,slots⟩,ks,held,banks,saved⟩
  dsimp only at *
  cases stack with
  | root =>
    cases ran
    exact ⟨.done done_,rfl⟩
  | @call _ _ _ _ _ _ _ _ saved member stack family parked resume =>
    obtain ⟨joined,back,next⟩ := resume.rejoin done_ parked family valid member saved.tail
    simp only [back] at ran
    cases ran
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
