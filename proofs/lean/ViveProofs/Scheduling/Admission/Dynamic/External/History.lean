-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Named
import ViveProofs.Scheduling.Admission.Dynamic.External.Terminal
import ViveProofs.Scheduling.Admission.Dynamic.History.Reports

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

def Logged (e : Session σ) (choices : List Bool) (ticks : List Nat) (stop_ : Machine.Stop) (n : Memory) (k : σ) :=
  ∃ vote marks held bs w, RecordedAt e.driver e.graph e.cfg e.policy vote e.start e.initial ticks marks
    (.returned stop_ held bs) (w,k) ∧ proposals vote ticks marks = choices ∧ w.memory = n

theorem Logged.path {e : Session σ} (h : Logged e choices ticks stop_ n k) (r : Bits) :
    Finished e (pack choices r) ticks stop_ (n,r,k) := by
  obtain ⟨_,_,_,_,_,run,rfl,mem⟩ := h
  exact ⟨_,_,_,History.recorded_script run r,mem⟩

theorem logged {e : Session σ} (fresh : ticks.Nodup) (hit : Finished e (pack pre marker) ticks out (n,marker,k)) :
    Logged e pre ticks out n k := by
  obtain ⟨_,_,_,done,mem⟩ := hit
  obtain ⟨_,_,run,eq⟩ := History.recorded done fresh
  exact ⟨_,_,_,_,_,run,packed eq.symm,mem⟩

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (law : c.Compatible xs poll) (fit : aligned c.proc xs)

include c ok service law fit

/-- Read the proposed and effective decisions from the
    stamps of a real execution, aligned with a source episode
    mentioning each group and observation in order. -/
theorem history (run : (c.session d cfg pol xs m h).run ticks vote = .ok (.returned stop_ held bs,w,k)) :
    ∃ marks log v slots, RecordedAt d p cfg pol vote (c.session d cfg pol xs m h).start
      (c.session d cfg pol xs m h).initial ticks marks (.returned stop_ held bs) (w,k) ∧
      Episode src pol (settled poll) name xs m h log v w.memory k ∧ Aligned pol (events vote ticks marks) log ∧
      stop_ = .returned v.isSome slots ∧ emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  obtain ⟨marks,seen_⟩ := hosted_log run
  let values := proposals vote ticks marks
  let x := (m,pack values marker,h)
  have done : Finished (c.session d cfg pol xs m h) x.2.1 ticks stop_ (w.memory,marker,k) :=
    ⟨_,_,_,History.recorded_script seen_ marker,rfl⟩
  obtain ⟨v,slots,val,out⟩ := c.terminal ok service law fit (x := x) done
  obtain ⟨log,eq,raw⟩ := named_iff.mp val
  exact ⟨marks,log,v,slots,seen_,raw,⟨packed eq,History.granted seen_⟩,out⟩

omit fit in
theorem trace {log : History.Record} (run : Episode src pol (settled poll) name xs m h log v n k) :
    ∃ bound slots, (∀ ticks : List Nat, ticks.Nodup → bound ≤ ticks.length →
      Logged (c.session d cfg pol xs m h) (votes log) ticks (.returned v.isSome slots) n k) ∧
      emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  have done := (named_iff (r := marker)).mpr ⟨log,rfl,run⟩
  obtain ⟨_,j,slots,time,body⟩ := (c.exact_iff (cfg := cfg) ok service law).mp done
  exact ⟨j,slots,fun _ fresh le => logged fresh (time.ready le),body⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
