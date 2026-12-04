-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Costs

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Deadline (Returns)
open History (marker)
open Vive.Compiler.Correspondence.Scheduling (phase)
variable {e : Session σ} {x : Store σ}

theorem Finished.returns (r : Finished e b ts out x) : Returns e b ts := by
  obtain ⟨_,_,_,go,_⟩ := r
  exact ⟨_,_,_,go,by cases out <;> intro bad <;> cases bad⟩

theorem Finished.longer (r : Finished e b (List.replicate n i) out x) (k : Nat) :
    Finished e b (List.replicate (n+k) i) out x := by
  obtain ⟨hs,bs,w,go,mem⟩ := r
  rw [←List.replicate_append_replicate]
  exact ⟨hs,bs,w,go.append idle,mem⟩

theorem Finished.focus (r : Finished e b (List.replicate n i) out x) (at_ : Returns e b (List.replicate k i)) :
    Finished e b (List.replicate k i) out x := by
  obtain ⟨_,_,_,path_,stop_⟩ := at_
  obtain ⟨_,done⟩ := finished_at path_ stop_
  have also := done.longer n
  rw [Nat.add_comm k n] at also
  obtain ⟨x',y⟩ := (r.longer k).same also
  rw [x',y]
  exact done

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (fit : aligned c.proc xs)

include c ok service fit

theorem framed_left {x z : Store σ} (done : Finished (c.session d cfg pol xs x.1 x.2.2) x.2.1 (List.replicate n 0) tag_ z) :
    ∃ v slots, tag_ = .returned v.isSome slots ∧ emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  obtain ⟨v,answer⟩ := c.left_terminal ok service fit done
  obtain ⟨_,_,slots,run,fields⟩ := (c.left_iff (cfg := cfg) ok service).mp answer
  exact ⟨v,slots,(done.same (run.focus done.returns)).1,fields⟩

theorem framed (free : c.Permutable xs poll) {z : Store σ}
    (done : Finished (c.session d cfg pol xs m h) b ts tag_ z) :
    ∃ v slots, tag_ = .returned v.isSome slots ∧ emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  obtain ⟨choices,left_⟩ := Ballots.transfer (order := List.replicate ts.length 0) c fit service free done (by simp) marker
  exact c.framed_left (x := (m,choices,h)) ok service fit left_

omit ok fit in
/-- At each particular turn budget the full set of physical
    outcomes can be read on a single left-priority order. -/
theorem at_length (free : c.Permutable xs poll) (fresh : ts.Nodup) :
    (∃ vote, c.ResultAt d cfg pol xs m h v n k ts vote) ↔
      aligned c.proc xs ∧ ∃ b, c.Done d cfg pol xs (m,b,h) v (n,marker,k) (List.replicate ts.length 0) := by
  constructor
  · rintro ⟨_,fit,slots,ls,bs,w,go,mem,ans⟩
    obtain ⟨b,run⟩ := scripted go marker
    have done : Finished (c.session d cfg pol xs m h) b ts (.returned v.isSome slots) (n,marker,k) := ⟨ls,bs,w,run,mem⟩
    obtain ⟨b',path⟩ := Ballots.transfer (order := List.replicate ts.length 0) c fit service free done (by simp) marker
    exact ⟨fit,b',slots,path,ans⟩
  · rintro ⟨fit,_,slots,done,ans⟩
    obtain ⟨_,ls,bs,w,path,mem⟩ := Ballots.transfer (order := ts) c fit service free done (by simp) marker
    obtain ⟨bits,go⟩ := path.restore fresh
    exact ⟨timed bits,fit,slots,ls,bs,w,go,mem,ans⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
