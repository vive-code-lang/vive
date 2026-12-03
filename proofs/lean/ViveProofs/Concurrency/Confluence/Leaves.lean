-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Machine

/-! For a successful selected instruction, project the next task to the
    parts that can affect future admitted instructions. In particular a
    call carries its actual window preflight and a fork carries the
    original armed slots and caller continuation. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference
open Scheduler (Activation)
open Vive.Runtime.Service (RunOptions)

def instruction : Instr → Bool
  | .step .choice .. | .step .joinStart .. => true
  | i => basic i

def Thread.eligible (a : Thread) := a.frame.proc.code[a.frame.pc]?.any instruction

private def child (p : Checked) (s : Slots) (arm : Parallel.Arm) : Result Machine.Frame := do
  let q ← Machine.findProc p arm.name
  return Machine.frame q (Interleaving.gather s arm)

private def fork (p : Checked) (policy : RunPolicy) (a : Thread) (no : Nat) : Result Job := do
  let f := a.frame
  if !policy.admitParallel && !f.proc.decl.body[f.pc]!.totalFork then
    return .live {a with frame := {f with pc := no}}
  let site ← Parallel.site f.proc f.pc
  let l ← child p f.slots site.left
  let r ← child p f.slots site.right
  let parked := moveArgs f.slots (site.left.slots ++ site.right.slots)
  return .join {a with frame := {f with slots := parked}} site (.live ⟨l,[]⟩) (.live ⟨r,[]⟩)

private def forecast (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (a : Thread) (m : Memory) : Result Job :=
  match a.frame.proc.code[a.frame.pc]! with
  | .step .joinStart _ n => fork p policy a n
  | .step .choice y n => .ok (.live {a with frame := {a.frame with pc := if cfg.branch then y else n}})
  | _ => (Machine.advance p policy a.frame a.stack m).map body

private theorem started {a : Activation} (atPC : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,v)) :
    fork p policy (thread a) n = .ok (job t) ∧ v.memory = w.memory := by
  simp only [Scheduler.active,Interleaving.hit atPC] at ran
  simp only [fork,thread]
  split at ran
  · rename_i denied
    rw [if_pos denied]
    cases ran
    exact ⟨rfl,rfl⟩
  · rename_i permit
    rw [if_neg permit]
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨site,gate,rest⟩ := Result.bind_ok ran
    obtain ⟨l,left,rest⟩ := Result.bind_ok rest
    obtain ⟨r,right,rest⟩ := Result.bind_ok rest
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok rest
    cases done
    change child p a.frame.slots site.left = .ok l at left
    change child p a.frame.slots site.right = .ok r at right
    simp only [gate,left,right,bind,Except.bind]
    exact ⟨rfl,rfl⟩

private theorem regular {a : Activation} (pc : a.frame.proc.code[a.frame.pc]? = some ins) (ok : basic ins) :
    Scheduler.active p cfg policy a w = Scheduler.advanceFrame p cfg policy a w ∧
      Scheduler.allocation? a.frame.proc.decl ins = none ∧
      forecast p cfg policy (thread a) m = (Machine.advance p policy a.frame a.stack m).map body := by
  simp only [Scheduler.active,forecast,thread,Interleaving.hit pc]
  cases ins <;> try exact ⟨rfl,rfl,rfl⟩
  case step op _ _ => cases op <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩

private theorem alternatives (ok : instruction i) :
    basic i ∨ (∃ y n, i = .step .choice y n) ∨ (∃ y n, i = .step .joinStart y n) := by
  unfold instruction at ok
  split at ok
  · exact .inr (.inl ⟨_,_,rfl⟩)
  · exact .inr (.inr ⟨_,_,rfl⟩)
  · exact .inl ok

private theorem selected (valid : (thread a).eligible) (ran : Scheduler.active p cfg policy a w = .ok (t,v)) (m : Memory) :
    forecast p cfg policy (thread a) m = .ok (job t) ∧ v.memory = apply w.memory (thread a).write := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [Thread.eligible,thread,pc,Option.any] at valid
  · contradiction
  rcases alternatives valid with ordinary | ⟨y,n,rfl⟩ | ⟨y,n,rfl⟩
  · obtain ⟨normal,free,plain⟩ := regular (p := p) (cfg := cfg) (policy := policy) (w := w) (m := m) pc ordinary
    rw [normal] at ran
    obtain ⟨u,step,same,mem⟩ := framed (by rw [Interleaving.hit pc]; exact free) ran
    obtain ⟨next,wrote⟩ := machine (by rw [pc]; exact ordinary) step m
    exact ⟨plain.trans (same ▸ next),mem.symm.trans wrote⟩
  · simp only [Scheduler.active,Interleaving.hit pc] at ran
    cases ran
    simp only [forecast,thread,Interleaving.hit pc,Thread.write,pc,bind,Option.bind,record]
    exact ⟨rfl,rfl⟩
  · obtain ⟨next,mem⟩ := started pc ran
    simp only [forecast,thread,Interleaving.hit pc,Thread.write,pc,bind,Option.bind,record]
    exact ⟨next,mem⟩

private theorem Local.valid (h : Local p cfg policy P a t) : P a := by cases h; assumption

private theorem Local.predicts (h : Local p cfg policy P a t) (valid : a.eligible) (m : Memory) :
    forecast p cfg policy a m = .ok t := by
  cases h with | take ran _ => exact (selected valid ran m).1

theorem determines : Determines (Local p cfg policy (fun a => a.eligible)) (Local p cfg policy P) := by
  intro a u v first other
  exact Except.ok.inj ((other.predicts first.valid {}).symm.trans (first.predicts first.valid {}))

def fields (xs : List Thread) := xs.filterMap Thread.write

def perform (xs : List Field) (m : Memory) := xs.foldl (fun store x => x.apply store) m

theorem Effects.performs (steps : Effects p cfg policy w xs z) (eligible : ∀ x ∈ xs, x.eligible) :
    z.memory = perform (fields xs) w.memory := by
  induction steps with
  | nil => rfl
  | @next a w t v xs z ran _ ih =>
    have first := (selected (eligible _ List.mem_cons_self) ran w.memory).2
    rw [ih (fun x h => eligible x (List.mem_cons_of_mem _ h)),first]
    cases h : (thread a).write <;> simp [fields,perform,apply,h]

end ViveProofs.Concurrency.Confluence
