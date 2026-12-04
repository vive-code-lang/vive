-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Route
import ViveProofs.Scheduling.Admission.Dynamic.External.Elapsed

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open History (marker)
variable {F : Family α} [Inhabited α] {g : Poller σ}

variable {r : ViveProofs.Concurrency.Interference.Source}

/-- Abstract a stateful supplier by the contract on each
    observed poll. The reconstructed execution can use
    a fresh choice for each invocation of the same symbol. -/
theorem move (valid_ : Support r F) (free : FlexibleRun r F) (allows : Selects F g)
    (done : Hosted.run (driver g) r.graph r.cfg r.policy r.start (r.world,h) ts vote = .ok (.returned out hs bs,w,k))
    (le : ts.length ≤ ys.length) :
    ∃ values b, Finished (boot r F values) b ys out (w.memory,marker,[]) := by
  obtain ⟨xs,code⟩ := replay (F := F) (g := g) allows done []
  obtain ⟨b,run⟩ := scripted code marker
  have end_ : Finished (boot r F xs) b ts out (w.memory,marker,[]) := ⟨hs,bs,w,run,rfl⟩
  exact reroute valid_ free end_ le [] marker

variable (c : Workers src p name target nominal) (ok : c.valid xs) (members : Valid F p c.names)
  (plan : c.Protected xs)
include c ok members plan

omit ok in
theorem moved (is_ : Selects F g) (hit : c.ResultAt (driver g) cfg pol xs m h v n k ts vote)
    (le : ts.length ≤ ys.length) :
    ∃ initial b, aligned c.proc xs ∧ c.Done (host F) cfg pol xs (m,b,initial) v (n,marker,[]) ys := by
  obtain ⟨fit,slots,hs,bs,w,run,mem,fields⟩ := hit
  obtain ⟨_,_,path⟩ := move (F := F) (g := g) (support (cfg := cfg) (pol := pol) (m := m) c fit members)
    (movable c fit members plan) is_ run le
  rw [mem] at path
  exact ⟨_,_,fit,slots,path,fields⟩

omit ok in
theorem at_order (is_ : Selects F g) (hit : c.ResultAt (driver g) cfg pol xs m h v n k ts vote)
    (fresh : ys.Nodup) (le : ts.length ≤ ys.length) :
    ∃ values vote', c.ResultAt (host F) cfg pol xs m values v n [] ys vote' := by
  obtain ⟨_,_,fit,slots,⟨hs,bs,w,path,mem⟩,fields⟩ := moved (F := F) (g := g) c members plan is_ hit le
  obtain ⟨bits,run⟩ := path.restore fresh
  exact ⟨_,timed bits,fit,slots,hs,bs,w,run,mem,fields⟩

theorem lexical (is_ : Selects F g) (hit : c.ResultAt (driver g) cfg pol xs m h v n k ts vote) :
    ∃ initial b, (source src pol (settled (tape F))).produces name xs (m,b,initial) v (n,marker,[]) := by
  obtain ⟨s,b,fit,done⟩ := moved (F := F) (g := g) (ys := List.replicate ts.length 0) c members plan is_ hit (by simp)
  exact ⟨s,b,(c.left_iff ok members.service).mpr ⟨fit,_,done⟩⟩

theorem framed (is_ : Selects F g) (fit : aligned c.proc xs)
    (run : (c.session (driver g) cfg pol xs m h).run ts vote = .ok (.returned out hs bs,w,k)) :
    ∃ v slots, out = .returned v.isSome slots ∧ emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  obtain ⟨values,b,path⟩ := move (F := F) (g := g) (ys := List.replicate ts.length 0)
    (support (cfg := cfg) (pol := pol) (m := m) c fit members) (movable c fit members plan) is_ run (by simp)
  exact c.framed_left (x := (m,b,values)) ok members.service fit path

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
