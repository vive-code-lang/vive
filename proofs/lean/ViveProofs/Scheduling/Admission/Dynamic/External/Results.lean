-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Duration
import ViveProofs.Scheduling.Admission.Dynamic.External.Left

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (yes : Runnable.Accepts p c.names d) (law : independent p)

include c ok service yes law

/-- The complete source response on one launch stream has
    one sharp turn threshold on every actual worker order. -/
theorem exact_iff {x z : Store σ} :
    (source src pol (settled poll)).produces name xs x v z ↔
      aligned c.proc xs ∧ ∃ n slots,
        Exact (c.session d cfg pol xs x.1 x.2.2) x.2.1 n (.returned v.isSome slots) z ∧
        emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  rw [c.left_iff (cfg := cfg) ok service yes]
  constructor
  · rintro ⟨fit,_,slots,done,ans⟩
    obtain ⟨n,_,time⟩ := duration (c.consistent fit service yes law) (c.available fit service.replies yes) done
    exact ⟨fit,n,slots,time,ans⟩
  · rintro ⟨fit,n,slots,time,ans⟩
    exact ⟨fit,n,slots,time.ready (by simp),ans⟩

theorem observed {x z : Store σ} (fit : aligned c.proc xs) (done : c.Done d cfg pol xs x v z ticks) :
    (source src pol (settled poll)).produces name xs x v z := by
  obtain ⟨slots,run,vals⟩ := done
  obtain ⟨n,_,time⟩ := duration (c.consistent fit service yes law) (c.available fit service.replies yes) run
  exact (c.exact_iff ok service yes law).mpr ⟨fit,n,slots,time,vals⟩

/-- Vary all scheduler timestamps and policies. Exactly the
    lexical responses over the possible decision streams occur,
    including the state after all issued native requests. -/
theorem outcomes :
    (∃ b r, (source src pol (settled poll)).produces name xs (m,b,h) v (n,r,k)) ↔
      ∃ ticks vote, c.ResultAt d cfg pol xs m h v n k ticks vote := by
  constructor
  · rintro ⟨_,_,run⟩
    exact c.realized ok service yes run
  · rintro ⟨ts,vote,fit,slots,ls,bs,w,run,mem,answer⟩
    obtain ⟨b,steps⟩ := scripted run (fun _ => true)
    exact ⟨b,_,c.observed ok service yes law fit (x := (m,b,h)) (z := (n,_,k)) ⟨slots,⟨ls,bs,w,steps,mem⟩,answer⟩⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
