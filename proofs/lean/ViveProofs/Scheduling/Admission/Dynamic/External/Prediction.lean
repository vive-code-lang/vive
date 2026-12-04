-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Forecast
import ViveProofs.Scheduling.Admission.Dynamic.External.Deadline

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
variable {trial : Poller τ} {real : Poller σ} {tested : Hosted.Driver τ} {d : Hosted.Driver σ} {project_ : τ → σ}
  {reason : τ → Option String}

def Scheduled (compiled : Result Checked) (target : String) (d : Hosted.Driver σ) (cfg : RunOptions)
    (pol : RunPolicy) (xs : Actuals) (x : Store σ) (n : Nat) (out : Behavior σ) :=
  AtRoot compiled target fun p q => ResolvedBy (Session.boot p cfg pol q (Lexical.Borrowed.callArgs xs (resultWidth q)) x.1 d x.2.2)
    x.2.1 xs (resultWidth q) n out

theorem Exact.budget {e : Session σ} {z : Store σ} (r : Exact e bits n tag_ z) (bound : Deadline.Budget e cap) : n ≤ cap := by
  have actual_ := bound.sufficient (List.range cap) (by simp)
  have length_ := r.limit.lower (Deadline.required (Deadline.available bound.sufficient) List.nodup_range actual_ bits)
  simpa using length_

namespace Translation
variable {α : Type} {src : Result α} {meaning : α → Lexical.Borrowed.Program} {compiled : Result Checked}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs)
  (law : Comparison c.graph c.workers.names project_ reason tested d trial real)
  (sync : c.workers.Compatible xs trial)
include c ok law sync

/-- Evaluate a trial supplier from source. If it completes
    after recording a diagnostic, every actual order reaches
    that diagnostic within the trial's worst-case deadline. -/
theorem predicts {x z : Store τ} (clear : reason x.2.2 = none)
    (val : interpret (src.map meaning) pol trial fuel tries name xs x = some (log,v,z)) :
    ∃ n, Meaning (src.map meaning) pol real name xs (Store.project project_ x) (forecast project_ reason v z) ∧
      Scheduled compiled target d cfg pol xs (Store.project project_ x) n (forecast project_ reason v z) := by
  obtain ⟨n,source_,actual_⟩ := c.workers.predict (cfg := cfg) ok law sync clear (c.reads.mp ⟨_,_,_,val⟩)
  exact ⟨n,⟨_,c.origin,source_⟩,c.at_root.mpr actual_⟩

theorem forecast_all (table : (Invocation.mk (src.map meaning) name trial pol xs m h).collect tries fuel = some rows)
    (bound : Deadline.Budget (c.workers.session tested cfg pol xs m h) n) (clean : reason h = none) (bits : Bits) :
    ∃ choices r v y k, (choices,v,y,k) ∈ rows ∧ bits = History.pack choices r ∧
      Meaning (src.map meaning) pol real name xs (m,bits,project_ h) (forecast project_ reason v (y,r,k)) ∧
      Scheduled compiled target d cfg pol xs (m,bits,project_ h) n (forecast project_ reason v (y,r,k)) := by
  obtain ⟨r,⟨v,y,k⟩,answer⟩ := Invocation.total table bits
  obtain ⟨pre,eq,known⟩ := (Invocation.response_iff _).mp answer
  obtain ⟨fit,j,_,time,fields⟩ := (c.workers.exact_iff (cfg := cfg) ok law.offered sync).mp ((c.stored _).mp answer)
  obtain ⟨source_,actual_⟩ := c.workers.forecast_time ok law fit clean time fields
  exact ⟨pre,r,v,y,k,(Invocation.listed table).mpr known,eq,⟨_,c.origin,source_⟩,c.at_root.mpr (actual_.later (time.budget bound))⟩

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
