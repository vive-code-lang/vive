-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Certificate
import ViveProofs.Scheduling.Admission.Dynamic.Terminal
import ViveProofs.Scheduling.Admission.Dynamic.Endless

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open ViveProofs.Expressions
open Interleaving
variable {α : Type} [Origin α] {src : Result α} {d : Hosted.Driver σ}

def evaluate (src : Result α) (policy : RunPolicy) (fuel : Nat) (name : String) (xs : Actuals) (m : Memory) (b : Bits) :=
  src.toOption.bind fun p => (source (Origin.program p) policy).evaluate fuel name xs (m,b)

def Terminates (src : Result α) (name : String) (policy : RunPolicy) (xs : Actuals) (m : Memory) (b : Bits) :=
  ∃ v n r, Produced src name policy xs m b v n r

namespace Certificate
variable (c : Certificate src compiled name target nominal)

include c in
theorem evaluated :
    Produced src name policy xs m b v n r ↔ ∃ fuel log, evaluate src policy fuel name xs m b = some (log,v,n,r) := by
  rw [c.produced]
  simp only [evaluate,c.resolved,Except.toOption,Option.bind]
  exact Vive.Compiler.Correspondence.Lexical.Borrowed.Program.evaluate_iff

variable (fit : aligned c.proc xs) (ok : c.assumptions xs m)
include fit ok

/-- Recover the lexical answer even when only the fact of
    a terminating execution and its raw frame are available. -/
theorem completed (run : (c.engine d cfg policy h xs m).Finished b ticks stop_ n r) :
    ∃ packet slots, Produced src name policy xs m b packet n r ∧ stop_ = .returned packet.isSome slots ∧
      emitted xs.length (resultWidth c.proc) packet slots ∧ returned xs slots := by
  obtain ⟨packet,slots,out,hs⟩ := c.workers.terminal fit ok c.one run
  exact ⟨packet,slots,c.produced.mpr out,hs⟩

theorem explanation (run : (c.engine d cfg policy h xs m).run ticks vote = .ok (.returned stop_ holds banks,w,last)) :
    ∃ packet slots, Produces src name policy xs m packet w.memory ∧ last = h ∧ stop_ = .returned packet.isSome slots ∧
      emitted xs.length (resultWidth c.proc) packet slots ∧ returned xs slots := by
  obtain ⟨b,script⟩ := scripted run (fun _ => true)
  have same := ((c.workers.model (d := d) (cfg := cfg) (h := h) fit).history script)
  obtain ⟨_,_,_,_,eq⟩ := same
  change last = h at eq
  subst last
  have done : (c.engine d cfg policy h xs m).Finished b ticks stop_ w.memory (fun _ => true) := ⟨_,_,w,script,rfl⟩
  obtain ⟨v,s,out,rest⟩ := c.completed fit ok done
  exact ⟨v,s,⟨_,_,out⟩,rfl,rest⟩

theorem missing (no : ¬Terminates src name policy xs m b) : (c.engine d cfg policy h xs m).Never b := by
  intro _ _ _ _ path_
  apply Classical.byContradiction
  intro ended
  obtain ⟨_,done⟩ := (c.workers.model fit).stopped path_ ended
  obtain ⟨_,_,result_,_⟩ := c.completed fit ok done
  exact no ⟨_,_,_,result_⟩

end Certificate

end ViveProofs.Scheduling.Admission.Dynamic
