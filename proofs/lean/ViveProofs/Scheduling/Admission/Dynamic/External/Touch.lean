-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Selected
import ViveProofs.Scheduling.Admission.Dynamic.External.During

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep.Intent (seeks)

def Touch (e : Session σ) (watch : Wants σ) (bits : Bits) (ticks : List Nat) (i : Nat) :=
  ∃ f x, Selected e bits ticks i f x ∧ RequestAt e.graph watch f x

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (fit : aligned c.proc xs)

include c ok service fit

/-- A source request with its operand packet, memory and host
    state after any number of previous waits is observable at
    the left-priority worker of the actual tree. -/
theorem left_touch {x : Store σ} (watch : Wants σ) :
    seeks (source src pol (settled poll)) (during poll watch).intent name xs x ↔
      ∃ n, Touch (c.session d cfg pol xs x.1 x.2.2) watch x.2.1 (List.replicate n 0) 0 := by
  rw [pending_iff c.toSequential ok fit (conforms_settled service.words),during_iff]
  constructor
  · rintro ⟨f,ks,state,prior,q,hit⟩
    obtain ⟨k,run⟩ := current_iff.mp prior
    obtain ⟨n,at_⟩ := (c.selects (cfg := cfg) (policy := pol) (x := x) (y := state) fit service (Engine.visible c.resolvedArms q)).mp ⟨k,ks,run⟩
    exact ⟨n,f,state,at_,q,hit⟩
  · rintro ⟨n,f,state,at_,q,hit⟩
    obtain ⟨k,ks,go⟩ := (c.selects fit service (Engine.visible c.resolvedArms q)).mpr ⟨n,at_⟩
    exact ⟨f,ks,state,current_iff.mpr ⟨k,go⟩,q,hit⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
