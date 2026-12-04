-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Elapsed

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open History (marker pack)
open Enumeration (Rows)

def affordable (e : Session σ) (rows : Rows α) (n : Nat) :=
  (rows.filter (fun r => (Deadline.clock e (pack r.1 marker) (List.replicate n 0)).isSome)).map Prod.snd

theorem affordable_iff {out : α} : out ∈ affordable e rows n ↔
    ∃ pre, (pre,out) ∈ rows ∧ Deadline.Returns e (pack pre marker) (List.replicate n 0) := by
  simp only [affordable,List.mem_map,List.mem_filter,Deadline.reads]
  exact ⟨fun ⟨⟨key,_⟩,val,rfl⟩ => ⟨key,val⟩,fun ⟨pre,ok⟩ => ⟨(pre,out),ok,rfl⟩⟩

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (law : c.workers.Permutable xs poll)
  (service : Supplies c.graph c.workers.names d poll)
include c ok law service

variable {rows : Rows (Output σ)} {tries fuel : Nat} {h : σ} {m : Memory} {pol : RunPolicy}
variable (table : (Invocation.mk (src.map meaning) name poll pol xs m h).collect tries fuel = some rows)
include table

/-- Exact outcome set on the given order and budget. One
    elapsed-time probe per lexical prefix suffices to filter
    out the results still beyond the given number of turns. -/
theorem within (fresh : ts.Nodup) :
    (v,n,k) ∈ affordable (c.workers.session d cfg pol xs m h) rows ts.length ↔
      ∃ vote, c.workers.ResultAt d cfg pol xs m h v n k ts vote := by
  rw [affordable_iff,c.workers.at_length service law fresh]
  constructor
  · rintro ⟨pre,member,time⟩
    have answer := (Invocation.response_iff (r := marker) _).mpr ⟨pre,rfl,(Invocation.listed table).mp member⟩
    obtain ⟨fit,_,slots,run,fields⟩ := (c.workers.left_iff (cfg := cfg) ok service).mp ((c.stored _).mp answer)
    exact ⟨fit,_,slots,run.focus time,fields⟩
  · rintro ⟨fit,b,slots,run,fields⟩
    have answer := (c.workers.left_iff (x := (m,b,h)) (z := (n,marker,k)) (cfg := cfg) ok service).mpr ⟨fit,_,slots,run,fields⟩
    obtain ⟨pre,rfl,known⟩ := (Invocation.response_iff _).mp ((c.stored (v,n,k)).mpr answer)
    exact ⟨pre,(Invocation.listed table).mpr known,run.returns⟩

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
