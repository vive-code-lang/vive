-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.During
import ViveProofs.Scheduling.Admission.Dynamic.External.Prefix

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep.Intent (seeks)
open Provider.Replay (Request)

def Probes (e : Session σ) (watch : Wants σ) (bits : Bits) (ticks : List Nat) :=
  ∃ f ks x, At e bits ticks f ks x ∧ RequestAt e.graph watch f x

theorem Probes.active {e : Session σ} {w : Wants σ} (r : Probes e w bits ticks) :
    ∃ a z h residue, e.path bits ticks (.active a) (z,h) residue ∧
      ∃ q : Request e.graph a.frame, w q.leaf q.values (z.memory,residue,h) := by
  obtain ⟨_,_,x,⟨a,z,path,rfl,rfl,mem⟩,req,hit⟩ := r
  exact ⟨a,z,_,_,path,req,by simpa [mem] using hit⟩

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (yes : Runnable.Accepts p c.names d) (external_ : outside p) (fit : aligned c.proc xs)

include c ok service yes external_ fit

/-- The source reaches a prepared call that can wait its way
    to the requested observation precisely when the real host
    does. The observation may precede the first reply or follow
    any finite number of waits, even for a permanent block. -/
theorem probes_left {x : Store σ} (watch : Wants σ) :
    seeks (source src pol (settled poll)) (during poll watch).intent name xs x ↔
      ∃ n, Probes (c.session d cfg pol xs x.1 x.2.2) watch x.2.1 (List.replicate n 0) := by
  rw [pending_iff c.toSequential ok fit (conforms_settled service.words),during_iff]
  constructor
  · rintro ⟨f,ks,state,prior,q,hit⟩
    have go : ∃ n, (engine poll).Path p pol (entry c.proc xs) [] x n f ks state := current_iff.mp prior
    obtain ⟨n,at_⟩ := (c.at_request (cfg := cfg) fit service yes external_ q).mp go
    exact ⟨n,f,ks,state,at_,q,hit⟩
  · rintro ⟨n,f,ks,state,at_,q,hit⟩
    have before := (c.at_request fit service yes external_ q).mpr ⟨n,at_⟩
    exact ⟨f,ks,state,current_iff.mpr before,q,hit⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
