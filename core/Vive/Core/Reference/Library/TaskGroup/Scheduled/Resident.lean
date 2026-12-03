-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Physical

/-! The only publication to the queue before a problematic
    lock comes from a proper earlier lane. Starting with
    typed jobs, transport therefore excludes every such
    first problematic observation. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Claim (Request)
open Dialogue (Method)
open Dialogue.Scheduled (Exception)
open Interleaving.Hosted (Driver)
open Lane (Handles)
open Vive.Memory (Interleave)
variable {f : Method p dst} {id : Handles} {d : Driver σ}

open Provider.Shared (install)
open SharedCell (full)
variable {before after : Store} {key_ : UInt64}

def Resident (f : Method p dst) (key_ : UInt64) (store : Store) :=
  ∀ ty desc, store.bank key_ = .ready ty desc → ∃ v, desc = full v ∧ Valid f v

theorem resident_ {u : Scope} {before : σ} (ready : u.ready load value flag before) (valid : Valid f value) :
    Resident f u.id.queue (load before) := by
  intro ty desc has
  unfold Scope.ready at ready
  simp [ready,Scope.state,install] at has
  exact ⟨value,has.2.symm,valid⟩

theorem Update.resident (old : Resident f key_ before) (move : Update m before x n after)
    (proper : Proper f x) : Resident f key_ after := by
  cases move <;> try exact old
  case other | malformed => cases proper
  case acquire =>
    intro ty desc has
    simp only [install] at has
    split at has
    · cases has
    · exact old _ _ has
  case unlock =>
    intro ty desc has
    simp only [install] at has
    split at has
    · exact ⟨_,(Provider.Shared.Cell.ready.inj has).2.symm,proper⟩
    · exact old _ _ has

theorem Update.excludes (old : Resident f id.queue before) (move : Update m before x n after)
    (problem : Problem f id d x) : False := by
  cases problem with
  | shape _ =>
    cases move with | malformed has bad =>
    obtain ⟨v,rfl,_⟩ := old _ _ has
    cases bad
  | invalid _ bad =>
    cases move with | acquire has =>
    obtain ⟨v,eq,h⟩ := old _ _ has
    exact bad (payload_eq eq ▸ h)

theorem Effects.excludes (old : Resident f id.queue before) (chain : Effects m before log n after) :
    ¬Disrupted f id d log := by
  intro bad
  induction bad generalizing m before with
  | here problem => cases chain with | step act _ => exact act.excludes old problem
  | next proper _ ih => cases chain with | step act tail => exact ih (act.resident old proper) tail

theorem Team.checked {l : Workers.Linked prog p q} {u : Scope} (s : Team l) (ports : Publication p d)
    (self_ : Machine.findProc p q.decl.name = .ok q) (old : Resident l.lane.method u.id.queue before)
    (source_ : run d p policy q (Workers.actual u pool count) log tag slots)
    (chain : Effects m before log n after) :
    tag = true ∧ Prefix (Workers.actual u pool count) slots ∧ TeamLog l.lane.method u.id policy pool count log :=
  (s.probed ports self_ count _ _ _ source_).resolve_left (chain.excludes old)

end Vive.Core.Reference.Library.TaskGroup.Scheduled
