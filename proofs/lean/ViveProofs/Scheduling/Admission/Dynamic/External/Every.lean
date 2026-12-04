-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Affordable

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
variable {trial : Poller τ} {real : Poller σ} {tested : Hosted.Driver τ} {d : Hosted.Driver σ} {project_ : τ → σ}
  {reason : τ → Option String}
open Scheduler (World Task Activation)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy}

open Deadline (Budget)
open History (marker)
open Enumeration (Rows)
variable {e : Session σ}

theorem affordable_full (bound : Budget e n) (time : n ≤ k) {out : α} :
    out ∈ affordable e rows k ↔ out ∈ rows.map Prod.snd := by
  rw [affordable_iff,List.mem_map]
  constructor
  · rintro ⟨pre,mem,_⟩
    exact ⟨(pre,out),mem,rfl⟩
  · rintro ⟨⟨pre,_⟩,mem,rfl⟩
    obtain ⟨t,s,b,run⟩ := (Deadline.available bound.sufficient).script (List.replicate k 0) (History.pack pre marker)
    exact ⟨pre,mem,t,s,b,run,Ballots.ends bound run (by simpa using time)⟩

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (fit : aligned c.proc xs)

include c ok service fit

theorem visible (free : c.Permutable xs poll) (done : Stops ((c.session d cfg pol xs m h).run ts vote)) :
    ∃ out : Output σ, c.ResultAt d cfg pol xs m h out.1 out.2.1 out.2.2 ts vote := by
  obtain ⟨tag_,hs,bs,⟨w,k⟩,run⟩ := done
  obtain ⟨b,past⟩ := scripted run marker
  have finish : Finished (c.session d cfg pol xs m h) b ts tag_ (w.memory,marker,k) := ⟨hs,bs,w,past,rfl⟩
  obtain ⟨v,slots,rfl,fields⟩ := c.framed ok service fit free finish
  exact ⟨(v,w.memory,k),fit,slots,hs,bs,w,run,rfl,fields⟩

end Workers

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (law : c.workers.Permutable xs poll)
  (service : Supplies c.graph c.workers.names d poll)
include c ok law service
variable {rows : Rows (Output σ)} {tries fuel : Nat} {h : σ} {m : Memory} {pol : RunPolicy}
variable {ts : List Nat}
variable (table : (Invocation.mk (src.map meaning) name poll pol xs m h).collect tries fuel = some rows)
  (bound : Budget (c.workers.session d cfg pol xs m h) n) (time : n ≤ ts.length)
include table bound time

theorem every (vote : Nat → Activation → Bool) :
    ∃ out ∈ rows.map Prod.snd, c.workers.ResultAt d cfg pol xs m h out.1 out.2.1 out.2.2 ts vote := by
  obtain ⟨⟨v,n,k⟩,run⟩ := c.workers.visible ok service (c.fitted table) law (bound.sufficient ts time vote)
  have mem := (c.all_outputs (cfg := cfg) ok law service table).mpr (c.occurs.mpr ⟨ts,vote,run⟩)
  exact ⟨(v,n,k),mem,run⟩

theorem full_order (mem : (v,x,k) ∈ rows.map Prod.snd) (fresh : ts.Nodup) :
    ∃ vote, c.workers.ResultAt d cfg pol xs m h v x k ts vote :=
  (c.within ok law service table fresh).mp ((affordable_full bound time).mpr mem)

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
