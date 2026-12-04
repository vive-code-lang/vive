-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Segments.Frame
import Vive.Core.Reference.Interleaving.Invocation

/-! Measure the pure scheduler instructions between interactions. Each turn in a delay is available at any private-bank state with the same reference memory. A peer can therefore update the host and issue additional private banks between turns. -/
namespace Vive.Core.Reference.Interleaving.Segments

open Scheduler (Activation World)
open Library.Adapter (Env)
abbrev Options := Vive.Runtime.Service.RunOptions
abbrev Thread := Scheduler.Task
variable {p : Checked} {W V I : Type} {e : Env W V}

def gate (a : Activation) := (a.frame.proc.code[a.frame.pc]? matches some (.step .joinStart ..))

def ordinary (a : Activation) := !gate a

theorem selected (free : ordinary a)
    (ok : Scheduler.active p cfg policy a w = .ok (t,v)) :
    Hosted.select d p cfg policy permit a (w,h) = .ok (t,v,h) := by
  have simple : gate a = false := by simpa [ordinary] using free
  change (if gate a && !a.frame.proc.decl.body[a.frame.pc]!.totalFork && !permit a then _ else Hosted.advance d p cfg policy a (w,h)) = _
  simp only [simple,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact Hosted.Invocation.ordinary ok

def available (p : Checked) (policy : RunPolicy) (mem : Memory) (P : Thread → Prop) (t : Thread) :=
  ∃ a, t = .active a ∧ ordinary a ∧
    ∀ (cfg : Options) (w : World), w.memory = mem → ∃ t v, Scheduler.active p cfg policy a w = .ok (t,v) ∧ v.memory = mem ∧ P t

def Delay (p : Checked) (policy : RunPolicy) (mem : Memory) (P : Thread → Prop) : Nat → Thread → Prop
  | 0,t => P t
  | k+1,t => available p policy mem (Delay p policy mem P k) t

theorem Delay.take {w : World} (wait_ : Delay p policy mem end_ (k+1) t) (memory : w.memory = mem) :
    ∃ t' v, Hosted.step d p cfg policy tick (w,h) t permit = .ok (t',v,h) ∧ v.memory = mem ∧ Delay p policy mem end_ k t' := by
  obtain ⟨a,rfl,free,next⟩ := wait_
  obtain ⟨_,_,eq,rest⟩ := next cfg w memory
  exact ⟨_,_,selected free eq,rest⟩

def Ready (head : Head p W V) (e : Env W V) := Delay p e.policy (e.memory 0) (head.at e)

def Leads (e : Library.Adapter.World I W V) (c : Cursor p W V) (head : Head p W V) (k : Nat) :=
  ∀ x a, c.at (e x) a → Ready head (e x) k (.active a)

theorem Leads.start (c : Cursor p W V) : Leads env c (.active c) 0 := fun _ _ ok => ⟨_,rfl,ok⟩

theorem Leads.step {env : Library.Adapter.World I W V} {c b : Cursor p W V}
    (one : Leads env c (.active b) 1) (tail : Leads env b head k) : Leads env c head (k+1) := by
  intro x a ok
  obtain ⟨_,_,ord,next⟩ := one x a ok
  refine ⟨_,by assumption,ord,?_⟩
  intro cfg w mem
  obtain ⟨_,_,step,stay,b,rfl,owns⟩ := next cfg w mem
  exact ⟨_,_,step,stay,tail _ _ owns⟩

structure Segment (env : Library.Adapter.World I W V) (c : Cursor p W V) where
  head : Head p W V
  length : Nat
  sound : Leads env c head length

def Segment.start (env : Library.Adapter.World I W V) (c : Cursor p W V) : Segment env c :=
  ⟨.active c,0,Leads.start c⟩

theorem Ready.classify {head : Head p W V} (r : Ready head e k t) :
    (∃ a, t = Scheduler.Task.active a) ∨ ∃ ok slots banks,
      k = 0 ∧ head = .returned ok slots ∧ t = Scheduler.Task.returned (.returned ok (e.slots slots)) noGrants banks := by
  cases k with
  | succ n => obtain ⟨a,rfl,_⟩ := r; exact .inl ⟨a,rfl⟩
  | zero =>
    cases head with
    | active _ => obtain ⟨a,rfl,_⟩ := r; exact .inl ⟨a,rfl⟩
    | returned ok slots => obtain ⟨banks,rfl⟩ := r; exact .inr ⟨ok,slots,banks,rfl,rfl,rfl⟩

end Vive.Core.Reference.Interleaving.Segments
