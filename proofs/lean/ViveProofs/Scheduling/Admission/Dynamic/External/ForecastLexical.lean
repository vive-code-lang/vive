-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.ForecastSet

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


namespace Workers
variable (c : Workers src p name target nominal) (ok : c.valid xs)
  (law : Comparison p c.names project_ reason tested d trial real)
  {x z : Store τ}
include c ok law

theorem forecast_left (clear : reason x.2.2 = none) (done : (source src pol (settled trial)).produces name xs x v z) :
    describes src pol real name xs (Store.project project_ x) (forecast project_ reason v z) := by
  obtain ⟨fit,n,slots,⟨ls,bs,w,path_,mem⟩,fields⟩ := (c.left_iff (cfg := {}) ok law.offered).mp done
  unfold forecast
  cases result_ : reason z.2.2
  · exact (c.left_iff (cfg := {}) ok law.service).mpr ⟨fit,n,slots,⟨ls,bs,w,law.test.before path_ result_,mem⟩,fields⟩
  · have bad : AtError (c.session d {} pol xs x.1 (project_ x.2.2)) x.2.1 (List.replicate n 0) _ :=
      law.test.interrupted path_ clear result_
    obtain ⟨_,_,fail⟩ := bad.first
    exact (c.first_error (cfg := {}) ok law.service fit).mpr ⟨_,fail⟩

end Workers

def SourceReport (src : Result Lexical.Borrowed.Program) (name : String) (poll : Poller σ) (pol : RunPolicy)
    (xs : Actuals) (m : Memory) (h : σ) : Result (Output σ) → Prop
  | .error msg => Diagnostics src name poll pol xs m h msg
  | .ok (v,n,k) => Yields src name poll pol xs m h v n k

namespace Translation
variable {α : Type} {src : Result α} {meaning : α → Lexical.Borrowed.Program} {compiled : Result Checked}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs)
  (law : Comparison c.graph c.workers.names project_ reason tested d trial real)
  (sync : c.workers.Permutable xs trial)
include c ok law sync
variable {rows : Enumeration.Rows (Output τ)} {tries fuel : Nat} {h : τ} {m : Memory} {pol : RunPolicy} {ts : List Nat}
variable (table : (Invocation.mk (src.map meaning) name trial pol xs m h).collect tries fuel = some rows)
  (clean : reason h = none)
include table clean


omit sync clean table in
theorem real_report (fit : aligned c.workers.proc xs)
    (r : SourceReport (src.map meaning) name real pol xs m (project_ h) out) :
    ReportsAt compiled target d cfg pol xs m (project_ h) out := by
  rw [ReportsAt,c.at_root]
  cases out with
  | error msg =>
    simp only [SourceReport,Diagnostics,c.origin,Except.ok.injEq] at r
    obtain ⟨_,b,rfl,hit⟩ := r
    exact c.workers.raises (x := (m,b,project_ h)) ok law.service fit hit
  | ok result_ =>
    obtain ⟨v,n,k⟩ := result_
    obtain ⟨b,r,fuel,tries,log,done⟩ := r
    exact c.occurs.mp (c.realized ok law.service done)

omit sync in
theorem forecast_source (mem : out ∈ possibilities rows project_ reason) :
    SourceReport (src.map meaning) name real pol xs m (project_ h) out := by
  obtain ⟨⟨v,n,k⟩,member,rfl⟩ := List.mem_map.mp mem
  obtain ⟨b,r,response⟩ := (Invocation.outcomes table).mp member
  have done := c.workers.forecast_left (x := (m,b,h)) ok law clean ((c.stored _).mp response)
  unfold forecast at done
  unfold consequence
  dsimp only at *
  cases key : reason k <;> rw [key] at done
  · exact ⟨b,r,c.reads.mpr done⟩
  · exact ⟨_,b,c.origin,done⟩

/-- A trial table specifies the exact set of source responses
    and diagnostics of the genuine supplier. The same set is
    attained in the compiled graph by the trial deadline. -/
theorem forecast_lexical : out ∈ possibilities rows project_ reason ↔
    SourceReport (src.map meaning) name real pol xs m (project_ h) out :=
  ⟨c.forecast_source ok law table clean,fun seen_ =>
    (c.forecast_set (cfg := {}) ok law sync table clean).mpr (c.real_report ok law (c.fitted table) seen_)⟩

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
