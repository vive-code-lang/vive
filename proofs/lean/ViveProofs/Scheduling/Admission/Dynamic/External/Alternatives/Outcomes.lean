-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Change

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open History (marker)
variable {F : Family α} [Inhabited α] {g : Poller σ}


/-- The lexical result under a finite list of permitted native
    replies and some sequence of discretionary launch choices. -/
def YieldsWith (F : Family α) (spec : Result Lexical.Borrowed.Program) (name : String) (pol : RunPolicy)
    (xs : Actuals) (m : Memory) (v : Option Packet) (n : Memory) :=
  ∃ labels, Yields spec name (tape F) pol xs m labels v n []

/-- A response from a real schedule using any stateful
    provider whose individual replies meet the contract. -/
def Observable (F : Family α) (compiled : Result Checked) (target : String) (cfg : RunOptions) (pol : RunPolicy)
    (xs : Actuals) (m : Memory) (v : Option Packet) (n : Memory) :=
  ∃ (σ : Type) (g : Poller σ), Selects F g ∧ ∃ h k, Occurs compiled target (driver g) cfg pol xs m h v n k

variable {β : Type} {src : Result β} {meaning : β → Lexical.Borrowed.Program} {compiled : Result Checked}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs)
  (valid_ : Valid F c.graph c.workers.names) (plan : c.workers.Protected xs)
include c ok valid_ plan

theorem contained (is_ : Selects F g) (hit : Occurs compiled target (driver g) cfg pol xs m h v n k) :
    YieldsWith F (src.map meaning) name pol xs m v n := by
  obtain ⟨_,_,got⟩ := c.occurs.mp hit
  obtain ⟨labels,b,run⟩ := lexical (F := F) (g := g) c.workers ok valid_ plan is_ got
  exact ⟨labels,b,marker,c.reads.mpr run⟩

/-- The contract-level outcome sets of the lexical source and
    the selected graph coincide. Stateful callbacks can share a
    symbol and use history to select among admissible replies. -/
theorem outcomes : YieldsWith F (src.map meaning) name pol xs m v n ↔ Observable F compiled target cfg pol xs m v n := by
  constructor
  · rintro ⟨labels,b,r,_,_,_,run⟩
    exact ⟨_,tape F,selects F,labels,[],c.realized ok valid_.service run⟩
  · rintro ⟨_,f,h,_,_,seen_⟩
    exact contained (F := F) (g := f) c ok valid_ plan h seen_

theorem least_time : YieldsWith F (src.map meaning) name pol xs m v n ↔
    ∃ cost, Threshold (fun ts => ∃ labels vote, c.workers.ResultAt (host F) cfg pol xs m labels v n [] ts vote) cost := by
  let P := fun ts => ∃ labels vote, c.workers.ResultAt (host F) cfg pol xs m labels v n [] ts vote
  have all_ : ∀ ts ys, P ts → ys.Nodup → ts.length ≤ ys.length → P ys := by
    rintro ts ys ⟨_,_,got⟩ fresh le
    exact at_order (F := F) (g := tape F) c.workers valid_ plan (selects F) got fresh le
  rw [←threshold_iff all_]
  constructor
  · rintro ⟨labels,b,r,_,_,_,run⟩
    obtain ⟨ts,vote,got⟩ := c.occurs.mp (c.realized (cfg := cfg) ok valid_.service run)
    exact ⟨ts,labels,vote,got⟩
  · rintro ⟨ts,_,_,got⟩
    exact contained (F := F) (g := tape F) c ok valid_ plan (selects F) (c.occurs.mpr ⟨_,_,got⟩)

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
