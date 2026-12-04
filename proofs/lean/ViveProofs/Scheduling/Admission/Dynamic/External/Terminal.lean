-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Results

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency.Serial (Known)

private theorem answer_ (c : Sequential src p name target nominal true) (ok : c.valid xs)
    (h : HostFrame.conforms p driver_) (fit : aligned c.proc xs)
    (run : Run p pol driver_ (entry c.proc xs) [] x n result_ z) :
    ∃ v, (source src pol driver_).produces name xs x v z := by
  have known : Known p (entry c.proc xs) [] := Known.entry (selected c)
  have go := run.offered known
  change Provider.Execution (Virtual.graph p) pol (supply p pol driver_)
    (Lexical.Borrowed.start (Virtual.worker p c.proc) xs (resultWidth (Virtual.worker p c.proc))) [] x.1 x.2 result_ z.1 z.2 at go
  rw [←c.worker,c.lexical.entry.valid.abi.width] at go
  have inputs_ := inputs c ok fit
  obtain ⟨v,_,value,_⟩ := (c.lexical.entry.serial pol).host_backward (c.lexical.closed.serial pol)
    (available h) rfl (c.fits ok) inputs_.1 go
  exact ⟨v,(produces c ok h).mp value⟩

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (law : c.Compatible xs poll) (fit : aligned c.proc xs)

include c ok service law fit

omit law in
theorem left_terminal {x z : Store σ} (done : Finished (c.session d cfg pol xs x.1 x.2.2) x.2.1 (List.replicate n 0) out z) :
    ∃ v, (source src pol (settled poll)).produces name xs x v z := by
  obtain ⟨_,_,route⟩ := finished (c.coupled fit service) done
  have known : Known p (entry c.proc xs) [] := Known.entry (selected c.toSequential)
  obtain ⟨_,_,_,path⟩ := Engine.reconstruct c.replayable c.local_ known route
  obtain ⟨_,_,small⟩ := compress path
  exact answer_ c.toSequential ok (conforms_settled service.words) fit small

/-- A physical completion witnesses the lexical response without
    assuming in advance that the terminal frame has its shape. -/
theorem terminal {x z : Store σ} (done : Finished (c.session d cfg pol xs x.1 x.2.2) x.2.1 ticks out z) :
    ∃ v slots, (source src pol (settled poll)).produces name xs x v z ∧ out = .returned v.isSome slots ∧
      emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  obtain ⟨k,_,limit⟩ := c.clock fit service law done
  have target_ := limit.ready (ticks := List.replicate k 0) (by simp)
  obtain ⟨v,value⟩ := c.left_terminal ok service fit target_
  obtain ⟨_,_,slots,exact_,fields⟩ := (c.exact_iff (cfg := cfg) ok service law).mp value
  exact ⟨v,slots,value,((exact_ _ _ _).mp done).2.1,fields⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
