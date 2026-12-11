-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Instructions
import ViveProofs.Concurrency.Interference.Diamond
import Vive.Core.Reference.Interleaving.Bridge.Allocation

/-! Keep the shared memory in the transition. Scheduler operations
    involving protocols or direct bank decisions need a larger state.
    Ordinary calls, jumps, returns and data instructions use the
    production machine transition. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference
open Confluence (Thread Job thread job)
open Scheduler (Activation)
open Vive.Runtime.Service (RunOptions)

def advance (p : Checked) (cfg : RunOptions) (policy : RunPolicy) : Action Memory := fun a m =>
  match a.frame.proc.code[a.frame.pc]? with
  | some (.step .joinStart _ no) => (Confluence.fork p policy a no).map (·,m)
  | some (.step .choice y n) => .ok (.live {a with frame := {a.frame with pc := if cfg.branch then y else n}},m)
  | _ => (Machine.advance p policy a.frame a.stack m).map (fun v => (Confluence.body v,Confluence.memory v))

export Vive.Core.Reference.Interleaving.Bridge.Allocation (basic allowed exposed)

def supports (a : Thread) := a.frame.proc.code[a.frame.pc]?.any (allowed a.frame.proc.decl)

def direct : Instr → Bool
  | .step .joinStart .. | .step .choice .. => false
  | _ => true

theorem agrees {a : Thread} (pc : a.frame.proc.code[a.frame.pc]? = some i) (plain : direct i) :
    advance p cfg policy a m = (Machine.advance p policy a.frame a.stack m).map
      (fun v => (Confluence.body v,Confluence.memory v)) := by
  unfold advance
  rw [pc]
  cases i <;> try rfl
  case step op _ _ => cases op <;> first | contradiction | rfl

theorem ordinary {a : Thread} (pc : a.frame.proc.code[a.frame.pc]? = some ins) (fit : basic a.frame.proc.decl ins) :
    advance p cfg policy a m = (Machine.advance p policy a.frame a.stack m).map
      (fun v => (Confluence.body v,Confluence.memory v)) := by
  apply agrees pc
  cases ins <;> try rfl
  case step op _ _ => cases op <;> first | contradiction | rfl

theorem normal {a : Activation} (pc : a.frame.proc.code[a.frame.pc]? = some ins) (fit : basic a.frame.proc.decl ins) :
    Scheduler.active p cfg policy a w = Scheduler.advanceFrame p cfg policy a w ∧ Scheduler.allocation? a.frame.proc.decl ins = none := by
  unfold Scheduler.active
  dsimp only
  rw [Interleaving.hit pc]
  cases ins <;> try exact ⟨rfl,rfl⟩
  case step op _ _ =>
    cases op <;> first | contradiction | exact ⟨rfl,Option.isNone_iff_eq_none.mp fit⟩

theorem active (ok : supports (thread a)) (ran : Scheduler.active p cfg policy a w = .ok (u,z)) :
    advance p cfg policy (thread a) w.memory = .ok (job u,z.memory) := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [supports,thread,pc,Option.any] at ok
  · contradiction
  unfold allowed at ok
  split at ok
  · obtain ⟨next,mem⟩ := Confluence.started pc ran
    simp only [advance,thread,pc]
    change (Confluence.fork p policy (thread a) _).map _ = _
    rw [next,mem]
    rfl
  · simp only [Scheduler.active,Interleaving.hit pc] at ran
    cases ran
    simp only [advance,thread,pc]
    rfl
  · obtain ⟨same,free⟩ := normal (p := p) (cfg := cfg) (policy := policy) (w := w) pc ok
    rw [same] at ran
    obtain ⟨_,move,before,after⟩ := Confluence.framed (by rw [Interleaving.hit pc]; exact free) ran
    rw [ordinary (a := thread a) pc ok]
    simp only [thread,move,Except.map,before,after]

theorem activePermitted {a : Activation} (pc : a.frame.proc.code[a.frame.pc]? = some ins)
    (ok : exposed a.frame.proc.decl ins) (permit : Confluence.Permit cfg a) (ran : Scheduler.active p cfg policy a w = .ok (u,z)) :
    advance p cfg policy (thread a) w.memory = .ok (job u,z.memory) := by
  rcases Bool.or_eq_true_iff.mp ok with simple | alloc
  · exact active (by simpa only [supports,thread,pc,Option.any_some] using simple) ran
  · have use_ : direct ins ∧ Scheduler.active p cfg policy a w = Scheduler.advanceFrame p cfg policy a w := by
      unfold Scheduler.active
      dsimp only
      rw [Interleaving.hit pc]
      cases ins <;> try contradiction
      rename_i op _ _
      cases op <;> first | contradiction | exact ⟨rfl,rfl⟩
    rw [use_.2] at ran
    obtain ⟨_,moved,body,mem⟩ := Confluence.permitted permit ran
    rw [agrees (a := thread a) pc use_.1]
    simp only [thread,moved,Except.map,body,mem]

theorem feasible {q : Proc} (simple : Confluence.basic i) : basic q i := by
  cases i <;> try rfl
  case step op _ _ => cases op <;> first | contradiction | rfl

theorem supported {d : Proc} (simple : Confluence.instruction i) : allowed d i := by
  cases i <;> try rfl
  case step op _ _ => cases op <;> first | contradiction | rfl

/-- On any other byte store an eligible instruction takes the same
    control path and replays the write recorded by its frame. -/
theorem replay {a : Thread} (simple : a.eligible) (ran : advance p cfg policy a m = .ok (u,z)) (other : Memory) :
    advance p cfg policy a other = .ok (u,Confluence.apply other a.write) := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [Thread.eligible,pc,Option.any] at simple
  · contradiction
  rcases Confluence.alternatives simple with simple | ⟨y,n,rfl⟩ | ⟨y,n,rfl⟩
  · have ok : a.frame.proc.code[a.frame.pc]?.any Confluence.basic := by rw [pc]; exact simple
    rw [ordinary pc (feasible simple)] at ran ⊢
    cases before : Machine.advance p policy a.frame a.stack m <;> simp only [before,Except.map] at ran
    · contradiction
    cases ran
    exact Confluence.replayed ok before other
  · simp only [advance,pc] at ran ⊢
    cases ran
    simp only [Thread.write,pc,bind,Option.bind]
    rfl
  · simp only [advance,pc] at ran ⊢
    cases before : Confluence.fork p policy a n <;> simp only [before,Except.map] at ran
    · contradiction
    cases ran
    simp only [Thread.write,pc,bind,Option.bind]
    rfl

theorem vary {a : Thread} (simple : a.eligible) (ran : advance p cfg policy a m = .ok (u,z)) :
    z = Confluence.apply m a.write := congrArg Prod.snd (Except.ok.inj (ran.symm.trans (replay simple ran m)))

end ViveProofs.Concurrency.Interference
