-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Workers
import ViveProofs.Scheduling.Admission.Fixed

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open ViveProofs.Concurrency
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet emitted resultWidth Verifier)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program Actuals aligned returned callArgs)
open Interleaving
variable {p : Checked} {d : Hosted.Driver σ}

namespace Workers
variable (c : Workers src p name target nominal)

theorem left (fit : aligned c.proc xs)
    (run : Passage p policy (entry c.proc xs) [] (m,b) len (.returned tag slots) (n,r)) :
    ∃ k ≤ len, 4*len+1 ≤ 5*k ∧ (c.engine d cfg policy h xs m).Finished b (List.replicate k 0) (.returned tag slots) n r := by
  obtain ⟨k,le,cost,route⟩ := replay (cfg := cfg) c.replayable (Serial.Known.entry c.lookup) run
  exact ⟨k,le,cost,(c.model fit).complete route⟩

theorem serial (fit : aligned c.proc xs)
    (run : (c.engine d cfg policy h xs m).Finished b (List.replicate count 0) answer n r) :
    ∃ k, 4*k+1 ≤ 5*count ∧ Passage p policy (entry c.proc xs) [] (m,b) k answer (n,r) := by
  obtain ⟨_,_,_,done,rfl⟩ := run
  obtain ⟨k,le,path_,_⟩ := (c.model fit).left done
  obtain ⟨i,_,pay,steps⟩ := reconstruct c.replayable c.parallel.closed (Serial.Known.entry c.lookup) path_
  exact ⟨i,by omega,steps⟩

/-- A fresh decision on every lexical launch exactly describes
    the corresponding left-priority worker execution. Each call
    consumes only the part of the stream that it requests. -/
theorem left_iff (ok : c.valid xs) :
    (source src policy).produces name xs (m,bits) v (n,rest) ↔
      aligned c.proc xs ∧ ∃ k, c.Done d cfg policy h xs m bits v n rest (List.replicate k 0) := by
  rw [c.toSequential.serial_iff c.parallel.closed ok]
  constructor
  · rintro ⟨fit,slots,_,pass,val,loan⟩
    obtain ⟨k,_,_,run⟩ := c.left (d := d) (cfg := cfg) (h := h) fit pass
    exact ⟨fit,k,slots,run,val,loan⟩
  · rintro ⟨fit,_,slots,path_,val,loan⟩
    obtain ⟨i,_,pass⟩ := c.serial fit path_
    exact ⟨fit,slots,i,pass,val,loan⟩

/-- Every returned source result occurs on an actual host.
    Timestamp choices realize different responses across
    repeated visits with identical active frames. -/
theorem realized (ok : c.valid xs) (produced : (source src policy).produces name xs (m,b) v (n,r)) :
    ∃ vote, Runs p c.proc policy d cfg h vote xs m v n := by
  obtain ⟨fit,_,slots,⟨hs,bs,w,run,mem⟩,result_,loans⟩ := (c.left_iff (d := d) (cfg := cfg) (h := h) ok).mp produced
  obtain ⟨ticks,vote,_,actual_⟩ := run.reproducible
  exact ⟨timed vote,fit,ticks,slots,hs,bs,w,actual_,mem,result_,loans⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic
