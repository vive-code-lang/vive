-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Replies
import ViveProofs.Scheduling.Admission.Dynamic.Return

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (HostFrame resultWidth emitted)
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned returned)
open ViveProofs.Concurrency
open Serial (current stop)

variable {poll : Poller σ} {x z : Store σ}

/-- Left-priority evaluation of the projected worker tree.
    Every waiting poll is one scheduled turn. The immediate
    children of a launch are local procedures, which may make
    ordinary provider requests inside their bodies. -/
theorem ordered_result (c : Sequential src p name target nominal true) (ok : c.valid xs)
    (h : HostFrame.conforms p (immediate poll)) (ready : Serial.replayable p) (inside : Engine.Children p) :
    (source src pol (settled poll)).produces name xs x v z ↔
      aligned c.proc xs ∧ ∃ slots n, (engine poll).ordered p cfg pol (current (entry c.proc xs) [] x) n (stop v.isSome slots z) ∧
        emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  rw [polled_result_iff c ok h]
  have known : Serial.Known p (entry c.proc xs) [] := Serial.Known.entry (selected c)
  constructor
  · rintro ⟨input,slots,_,run,answer⟩
    obtain ⟨n,_,_,go⟩ := Engine.replay (cfg := cfg) (fun _ => inside) ready known run
    exact ⟨input,slots,n,go,answer⟩
  · rintro ⟨input,slots,_,go,answer⟩
    obtain ⟨n,_,_,run⟩ := Engine.reconstruct ready inside known go
    exact ⟨input,slots,n,run,answer⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
