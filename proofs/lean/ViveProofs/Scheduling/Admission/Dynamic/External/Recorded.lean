-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.History
import ViveProofs.Scheduling.Admission.Dynamic.External.Enumeration

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open History (Record votes pack packed marker RecordedAt events proposals Aligned)
open Lexical.SmallStep (Finite start)
open Vive.Compiler.Correspondence.Tasks.History (Stamp hosted_log)

def Reported (compiled : Result Checked) (target : String) (d : Hosted.Driver σ) (cfg : RunOptions)
    (pol : RunPolicy) (xs : Actuals) (m : Memory) (h : σ) (choices : List Bool) (out : Output σ) :=
  AtRoot compiled target fun p q => ∃ ticks slots, Logged (Session.boot p cfg pol q (Lexical.Borrowed.callArgs xs (resultWidth q)) m d h)
    choices ticks (.returned out.1.isSome slots) out.2.1 out.2.2 ∧ emitted xs.length (resultWidth q) out.1 slots ∧ returned xs slots

namespace Invocation
theorem marked {q : Invocation σ} : q.grants bs out ↔ q.response (pack bs marker) marker out := by
  rw [response_iff]
  constructor
  · exact fun h => ⟨bs,rfl,h⟩
  · rintro ⟨ys,eq,v⟩
    rwa [packed eq]
end Invocation

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (separated : c.workers.Compatible xs poll) (fit : aligned c.workers.proc xs)
include c ok separated fit
variable (service : Supplies c.graph c.workers.names d poll)
include service

/-- The original program completes on exactly the grant lists
    that the selected scheduler reads from its actual policy.
    The result includes both the memory and the supplier state. -/
theorem report_iff :
    (Invocation.mk (src.map meaning) name poll pol xs m h).grants bs out ↔ Reported compiled target d cfg pol xs m h bs out := by
  rw [Reported,c.at_root,Invocation.marked,c.stored]
  constructor
  · intro val
    obtain ⟨_,k,slots,time,n⟩ := (c.workers.exact_iff (cfg := cfg) ok service separated).mp val
    exact ⟨List.range k,slots,logged List.nodup_range (time.ready (by simp)),n⟩
  · rintro ⟨ts,slots,seen_,fields⟩
    exact c.workers.observed ok service separated fit ⟨slots,seen_.path marker,fields⟩

omit fit in
theorem recorded (table : (Invocation.mk (src.map meaning) name poll pol xs m h).collect tries fuel = some rows) :
    (bs,out) ∈ rows ↔ Reported compiled target d cfg pol xs m h bs out := by
  obtain ⟨_,_,answer⟩ := Invocation.total table marker
  have fit := shaped c.workers.toSequential ((c.stored _).mp answer)
  exact (Invocation.listed table).trans (c.report_iff ok separated fit service)

omit fit in
theorem projection (table : (Invocation.mk (src.map meaning) name poll pol xs m h).collect tries fuel = some rows)
    (f : Output σ → β) :
    (bs,v) ∈ rows.map (fun r => (r.1,f r.2)) ↔ ∃ out, Reported compiled target d cfg pol xs m h bs out ∧ f out = v := by
  constructor
  · intro hit
    obtain ⟨⟨_,out⟩,mem,same⟩ := List.mem_map.mp hit
    obtain ⟨rfl,eq⟩ := Prod.mk.inj same
    exact ⟨out,(c.recorded ok separated service table).mp mem,eq⟩
  · rintro ⟨out,mem,rfl⟩
    exact List.mem_map.mpr ⟨_,(c.recorded ok separated service table).mpr mem,rfl⟩

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
