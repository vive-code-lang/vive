-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Leaves
import ViveProofs.Concurrency.Interference.Diamond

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

def basic (d : Proc) : Instr → Bool
  | .step (.bank ..) .. | .step (.protocol ..) .. | .step .joinStart .. | .step .choice .. => false
  | ins => (Scheduler.allocation? d ins).isNone

def allowed (d : Proc) : Instr → Bool
  | .step .joinStart .. | .step .choice .. => true
  | ins => basic d ins

def supports (a : Thread) := a.frame.proc.code[a.frame.pc]?.any (allowed a.frame.proc.decl)

def direct : Instr → Bool
  | .step .joinStart .. | .step .choice .. => false
  | _ => true

theorem agrees {a : Thread} (pc : a.frame.proc.code[a.frame.pc]? = some i) (plain : direct i) :
    advance p cfg policy a m = (Machine.advance p policy a.frame a.stack m).map
      (fun v => (Confluence.body v,Confluence.memory v)) := by
  simp only [advance,pc]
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
  constructor
  · simp only [Scheduler.active,Interleaving.hit pc]
    cases ins <;> try rfl
    case step op _ _ => cases op <;> first | contradiction | rfl
  · unfold basic at fit
    split at fit <;> first | contradiction | exact Option.isNone_iff_eq_none.mp fit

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

/-- Operations projected by the serial and scheduled machines once
    a bank preflight, if present, agrees with the serial allocator. -/
def exposed (d : Proc) (i : Instr) := allowed d i || (Scheduler.allocation? d i).isSome

theorem activePermitted {a : Activation} (pc : a.frame.proc.code[a.frame.pc]? = some ins)
    (ok : exposed a.frame.proc.decl ins) (permit : Confluence.Permit cfg a) (ran : Scheduler.active p cfg policy a w = .ok (u,z)) :
    advance p cfg policy (thread a) w.memory = .ok (job u,z.memory) := by
  rcases Bool.or_eq_true_iff.mp ok with simple | alloc
  · exact active (by simpa only [supports,thread,pc,Option.any_some] using simple) ran
  · have use_ : direct ins ∧ Scheduler.active p cfg policy a w = Scheduler.advanceFrame p cfg policy a w := by
      simp only [Scheduler.active,Interleaving.hit pc]
      cases ins <;> try contradiction
      rename_i op _ _
      cases op <;> first | contradiction | exact ⟨rfl,rfl⟩
    rw [use_.2] at ran
    obtain ⟨_,moved,body,mem⟩ := Confluence.permitted permit ran
    rw [agrees (a := thread a) pc use_.1]
    simp only [thread,moved,Except.map,body,mem]

end ViveProofs.Concurrency.Interference
