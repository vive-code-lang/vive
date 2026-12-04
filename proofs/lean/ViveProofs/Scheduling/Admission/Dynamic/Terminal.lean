-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Results

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open ViveProofs.Concurrency
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet emitted resultWidth Verifier)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program Actuals aligned returned callArgs)
open Interleaving
variable {p : Checked} {d : Hosted.Driver σ}

namespace Workers
variable (c : Workers src p name target nominal) (fit : aligned c.proc xs) (valid : c.assumptions xs m) (one : single p)
include fit valid one

/-- A terminal scheduler state entails a source outcome. Its
    status and complete frame have the declared result shape. -/
theorem terminal (run : (c.engine d cfg policy h xs m).Finished b ticks tag n r) :
    ∃ v slots, (source src policy).produces name xs (m,b) v (n,r) ∧ tag = .returned v.isSome slots ∧
      emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  obtain ⟨k,_,limit⟩ := (c.stable fit valid.2 one).timing run
  obtain ⟨i,_,serial_⟩ := c.serial fit (limit.complete (ticks := List.replicate k 0) (by simp))
  have physical := serial_.offered (Serial.Known.entry c.lookup)
  obtain ⟨v,read⟩ := c.toSequential.observes valid.1 fit physical
  obtain ⟨_,_,slots,exact_,fields⟩ := (c.exact_iff (d := d) (cfg := cfg) (h := h) valid one).mp read
  exact ⟨v,slots,read,((exact_ _ _ _ _).mp run).2.1,fields⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic
