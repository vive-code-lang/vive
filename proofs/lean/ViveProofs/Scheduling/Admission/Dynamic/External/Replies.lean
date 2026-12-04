-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Settlement
import ViveProofs.Scheduling.Admission.Dynamic.External.Delay
import ViveProofs.Scheduling.Admission.Dynamic.External.Protocol

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (HostFrame resultWidth emitted)
open Lexical.SmallStep (Blocks)
open Lexical.Borrowed (aligned returned)

def delayed (poll : Poller σ) : Watch σ :=
  ⟨fun _ => False,fun leaf args x =>
    (∃ msg, Reports (poll leaf args x.1) x.2.2 msg) ∨ Spins (poll leaf args x.1) x.2.2⟩

theorem delayed_eq (poll : Poller σ) : unanswered (settled poll) = delayed poll := by
  unfold delayed unanswered
  congr 1
  funext leaf args x
  exact propext failed_iff

variable {poll : Poller σ} (c : Sequential src p name target nominal true) (ok : c.valid xs)
  (h : HostFrame.conforms p (immediate poll)) {x z : Store σ}
include c ok h

/-- The atomic lexical request includes the final reply of all
    preceding waits, which reappear as serial turns individually. -/
theorem polled_result_iff :
    (source src pol (settled poll)).produces name xs x v z ↔
      aligned c.proc xs ∧ ∃ slots n, Polled p pol poll (entry c.proc xs) [] x n (.returned v.isSome slots) z ∧
        emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  rw [result_iff c ok (conforms_settled h)]
  constructor
  · rintro ⟨fit,s,_,run,rest⟩
    obtain ⟨n,_,steps⟩ := expand run
    exact ⟨fit,s,n,steps,rest⟩
  · rintro ⟨fit,s,_,run,rest⟩
    obtain ⟨n,_,steps⟩ := compress run
    exact ⟨fit,s,n,steps,rest⟩

/-- A blocked lexical request has a diagnostic after finite
    waiting or an infinite sequence of unanswered polls. -/
theorem withheld_iff (fit : aligned c.proc xs) :
    Blocks (source src pol (settled poll)) name xs x ↔
      Physical.Pending p pol (settled poll) (delayed poll) (root c.proc xs x) := by
  rw [blocked_iff c ok fit (conforms_settled h),delayed_eq]

end ViveProofs.Scheduling.Admission.Dynamic.External
