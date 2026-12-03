-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Prefix

/-! VC-018. Attribute a reported fault to the actual final instruction
    of a serial execution, including calls through a provider oracle. -/
namespace ViveProofs.Diagnostics
open Vive.Core Reference Reference.Machine

/-- The internal worker, recorded location and authored name of the procedure. -/
structure Site where
  worker : String
  location : String
  procedure : String := worker
  deriving DecidableEq, Repr

def Site.message (site : Site) :=
  s!"{site.location}: fault in procedure '{site.procedure}'"

/-- When the declaration has no line at this PC, the runtime uses its header. -/
def siteAt (q : CheckedProc) (pc : Nat) : Site :=
  ⟨q.decl.name,(q.decl.body[pc]?.map (·.location)).getD q.decl.location,q.decl.sourceName⟩

private theorem ordinary_fault (ran : advance p policy f stack m = .ok (.stop (.fault why) n)) :
    f.proc.code[f.pc]? = some .fault := by
  generalize eq : (Next.stop (.fault why) n) = next at ran
  cases InstructionStep.observed ran with
  | fault site => exact site
  | ret site => cases stack <;> cases eq
  | _ => cases eq

/-- The exact text the interpreter emits. A provider may return a refusal,
    which resumes its caller. Only the local fault instruction stops the run
    with a fault diagnostic. -/
theorem fault_step (step : Provider.Step p policy oracle f ks m start (.stop (.fault msg) n) final) :
    f.proc.code[f.pc]? = some .fault ∧ msg = (siteAt f.proc f.pc).message ∧ final = start := by
  cases step with
  | ordinary ran =>
    have hit := ordinary_fault ran
    simp only [advance,hit,pure,Except.pure,Except.ok.injEq] at ran
    cases ran
    exact ⟨hit,rfl,rfl⟩
  | foreign call => cases call

/-- The identified call stack and PC were reached from the given entry.
    The final instruction is a fault that unwinds into the reported memory. -/
structure Fault (p : Checked) (root : CheckedProc) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (initial : Memory) (start : σ) (f : Frame) (stack : List Continuation)
    (before after : Memory) (final : σ) : Prop where
  reached : Provider.Prefix p policy oracle root args initial start f stack before final
  instruction : f.proc.code[f.pc]? = some .fault
  unwound : advance p policy f stack before = .ok (.stop (.fault (siteAt f.proc f.pc).message) after)

private theorem decompose (ran : Provider.Execution p policy oracle g ls mem state out n final)
    (prior : Provider.Prefix p policy oracle root args m start g ls mem state) (stop : out = .fault msg) :
    ∃ f ks before, Fault p root policy oracle args m start f ks before n final ∧
      msg = (siteAt f.proc f.pc).message := by
  induction ran with
  | next step _ ih => exact ih (.next prior step) stop
  | stop step =>
    cases stop
    obtain ⟨at_, same, rfl⟩ := fault_step step
    cases step with
    | foreign call => cases call
    | ordinary ran => exact ⟨_,_,_,⟨prior,at_,by rwa [←same]⟩,same⟩

private theorem append (prior : Provider.Prefix p policy oracle root args m start f ks mem state)
    (ran : Provider.Execution p policy oracle f ks mem state out n final) :
    Provider.Execution p policy oracle (frame root args) [] m start out n final := by
  induction prior with
  | begin => exact ran
  | next _ step ih => exact ih (.next step ran)

/-- A fault report is possible exactly when an execution reaches the
    corresponding fault site and unwinds there. -/
theorem fault_iff :
    Provider.Execution p policy oracle (frame root args) [] m start (.fault msg) n final ↔
    ∃ f ks before, Fault p root policy oracle args m start f ks before n final ∧
      msg = (siteAt f.proc f.pc).message := by
  constructor
  · exact fun ran => decompose ran .begin rfl
  · rintro ⟨f,ks,before,fault,rfl⟩
    exact append fault.reached (.stop (.ordinary fault.unwound))

theorem proc_name {p : Checked} (found : p.findProc? name = some q) : q.decl.name = name := by
  rw [Checked.findProc?_eq] at found
  simpa using List.find?_some found

theorem reached_worker (entry : p.findProc? name = some root)
    (ran : Provider.Prefix p policy oracle root args initial start f ks m host) :
    p.findProc? f.proc.decl.name = some f.proc := by
  have supply : Provider.Supplies p oracle (fun _ _ _ _ => True) := by simp [Provider.Supplies]
  obtain ⟨_,saved,_⟩ := ran.current supply
  generalize f.proc = q at saved ⊢
  cases saved with
  | root => rwa [proc_name entry]
  | push _ _ _ _ found _ =>
    rw [←Checked.findProc?_eq] at found
    rwa [proc_name found]

end ViveProofs.Diagnostics
