-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Hosted

/-! An internal wait is the response of the resolved protocol primitive.
    A loop with an ordinary back edge may also revisit the same state. -/
namespace Vive.Core.Reference.Interleaving.Waiting
open Scheduler (Activation Task World)
open Runtime.Service (RunOptions)
open Authority (Store Action Ready Plan action selected runtime event resolve protocol_iff)

def blocks (g : Store) : Option Action → Bool
  | some cmd => (runtime.prim cmd.op cmd.held g cmd.event matches some .wait)
  | none => false

def blocked (cfg : RunOptions) (g : Store) (task : Task) (tick : Nat) :=
  blocks g (selected cfg tick task)

/-- All choices of the next tick select an internal protocol wait.
    A terminal task, propagating fault or ready join has no such command. -/
def Deadlocked (cfg : RunOptions) (g : Store) (task : Task) :=
  ∀ tick, blocked cfg g task tick = true

variable {w : World} {p : Checked} {plan : Plan p} {id : Nat}

theorem action_wait {a : Activation} (wait : blocks g (action cfg a)) :
    ∃ op y n cmd, a.frame.proc.code[a.frame.pc]? = some (.step (.protocol op) y n) ∧
      resolve a.frame.slots op = .ok cmd ∧ runtime.prim cmd a.held g (event cfg) = some .wait := by
  unfold action at wait
  have protocol : ∃ op y n, a.frame.proc.code[a.frame.pc]? = some (.step (.protocol op) y n) := by
    cases site : a.frame.proc.code[a.frame.pc]? <;> rw [site] at wait
    · contradiction
    rename_i ins
    cases ins <;> try contradiction
    case step op _ _ => cases op <;> first | contradiction | exact ⟨_,_,_,rfl⟩
  obtain ⟨op,y,n,site⟩ := protocol
  rw [site] at wait
  cases read : resolve a.frame.slots op with
  | error => simp [read,Except.toOption,Option.map,blocks] at wait
  | ok cmd =>
    have waited : runtime.prim cmd a.held g (event cfg) = some .wait := by
      simp only [read,Except.toOption,Option.map,blocks] at wait
      split at wait <;> first | assumption | contradiction
    exact ⟨_,_,_,_,site,read,waited⟩

/-- A resolved protocol wait leaves the active frame and its world untouched. -/
theorem blocked_active {a : Activation} (rows : a.held.1.1 = []) (wait : blocks w.protocols (action cfg a)) :
    Scheduler.active p cfg policy a w = .ok (.active a,w) := by
  obtain ⟨_,_,_,cmd,site,read,waited⟩ := action_wait wait
  simp only [Scheduler.active,hit site]
  exact (protocol_iff rows).mpr ⟨cmd,.wait,read,waited,rfl⟩

private theorem blocked_child (wait : blocked cfg g (.joining a site cut l r) tick) :
    ((branches l r).leftAt tick ∧ blocked cfg g l (tick/2)) ∨
    ((branches l r).rightAt tick ∧ blocked cfg g r (tick/2)) := by
  rw [blocked,Authority.selected_join] at wait
  rcases (branches l r).atTick tick with finished | left | right
  · rw [finished] at wait; contradiction
  · rw [Branch.pick_left left] at wait; exact .inl ⟨left,wait⟩
  · rw [Branch.pick_right right] at wait; exact .inr ⟨right,wait⟩

private theorem blocked_visit (advance : Activation → σ → Result (Task × σ))
    (stays : ∀ a, a.held.1.1 = [] → blocks g (action cfg a) → advance a host = .ok (.active a,host))
    (ready : Ready plan id g d q t) (wait : blocked cfg g t tick) :
    Scheduler.visit advance tick host t = .ok (t,host) := by
  induction ready generalizing tick with
  | active stack point =>
    obtain ⟨_,held,_⟩ := point.state
    exact stays _ held.rows wait
  | done | fault => contradiction
  | joining member stack family join left right il ir =>
    rcases blocked_child wait with ⟨chosen,child⟩ | ⟨chosen,child⟩
    · exact JoinStep.runs (.left chosen (il child))
    · exact JoinStep.runs (.right chosen (ir child))

/-- A tick that selects a blocked protocol does not change any part
    of the frame tree, memory, physical banks or protocol state. -/
theorem blocked_step (ready : Ready plan id w.protocols d q t) (wait : blocked cfg w.protocols t tick) :
    Scheduler.step p cfg policy tick w t = .ok (t,w) :=
  blocked_visit _ (fun _ h b => blocked_active h b) ready wait

theorem blocked_hosted (ready : Ready plan id w.protocols d q t) (wait : blocked cfg w.protocols t tick) :
    Hosted.step driver p cfg policy tick (w,host) t admit = .ok (t,w,host) := by
  apply blocked_visit _ _ ready wait
  intro a rows blocked_
  have step := blocked_active (p := p) (policy := policy) rows blocked_
  obtain ⟨_,_,_,_,site,_⟩ := action_wait blocked_
  simp only [Hosted.select,site,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  unfold Hosted.advance Hosted.observe
  split <;> rename_i eq
  · cases step.symm.trans eq; rfl
  · cases step.symm.trans eq

theorem Deadlocked.unfinished (stuck : Deadlocked cfg g task) : ∀ stop held banks, task ≠ .returned stop held banks := by
  intro _ _ _ eq
  subst task
  have := stuck 0
  contradiction

/-- A fixed service configuration can never escape an internal deadlock
    by choosing a different sequence of workers. -/
theorem Deadlocked.run (stuck : Deadlocked cfg w.protocols t) (ready : Ready plan id w.protocols d q t) (ticks : List Nat) :
    Schedule.run p cfg policy t w ticks = .ok (t,w) := by
  induction ticks with
  | nil => rfl
  | cons tick rest ih =>
    rw [Schedule.run,blocked_step ready (stuck tick)]
    exact ih

end Vive.Core.Reference.Interleaving.Waiting
