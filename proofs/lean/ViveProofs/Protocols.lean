-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Scheduler
import ViveProofs.Protocols.Variants
import ViveProofs.Protocols.Transaction
import ViveProofs.Protocols.Reference
import ViveProofs.Protocols.Library
import ViveProofs.Protocols.Sync
import ViveProofs.Protocols.Scheduled
import ViveProofs.Protocols.Callbacks
import ViveProofs.Protocols.Foreign
import ViveProofs.Protocols.Native

/-!
# Linked protocols (VC-009 through VC-011)

`assessed_main` starts from the scheduler assessment used by the coverage
query on a selected Core graph. Its conclusion describes the assessment's
erased service image. The allocation and transaction histories both observe
operations under the same schedule.

For the production interpreter, `Reference.service` reads a captured file.
`Service.history` establishes the journal and terminal grants through
arbitrary paths of actual scheduler and provider steps. `Reference.receipt_after_lost_ack`
identifies the unique receipt on any returned continuation of a delivered
transaction whose acknowledgment has been lost.
-/

namespace ViveProofs.Protocols

open Vive
open Vive.Language
open Vive.Model.Scheduler (Checked Executable Returned)
open Vive.StandardHistory (HeapPrefix HeapUnwind)

/-- Each elided word operation preserves the projected argument bank
    and memory. The scheduler admits its Reference successor. -/
theorem localWord_step {rt : Language.Runtime X Standard.Op Standard.Cut E G} (turn : Language.Turn E)
    (site : Frame.WordGraph.localWord? n op yes no = some ins) (ran : Core.Reference.runOp policy s mem op = .ok out) :
    (∀ i < n, out.slots[i]? = s[i]?) ∧ out.mem = mem ∧
      Language.dispatch rt {turn with branch := out.ok} f pc x g ins =
        some (.active f (Language.pick (yes,no) out.ok) x,g) := by
  have same (dst : Nat) (h : n ≤ dst) (w : UInt64) :
      ∀ i < n, (s.set! dst (some (.word w)))[i]? = s[i]? := by
    intro i hi
    have ne : dst ≠ i := by omega
    simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,ne]
  unfold Frame.WordGraph.localWord? at site
  split at site <;> try contradiction
  all_goals
    try split at site <;> try contradiction
    cases site
    obtain ⟨_,_,ran⟩ := Core.Result.bind_ok ran
    try obtain ⟨_,_,ran⟩ := Core.Result.bind_ok ran
    cases ran
    first | exact ⟨same _ (by assumption) _,rfl,rfl⟩ | exact ⟨by intros; rfl,rfl,rfl⟩

/-- A finite schedule can stop inside a call or fork. Heap owners and the
transaction handle are accounted for at that point. When main returns, the
FIFO is closed and drained, any granted publication has been observed, and
any granted transaction has exactly one matching terminal event. -/
def ServiceSpec {p : Checked} (e : Executable p) : Prop :=
  ∀ (id : Nat) (ts : List (Turn Standard.Event)),
    let issued := StandardHistory.history 1 Standard.ticket p.image (start e id) e.shared ts
    ∃ s g, run runtime p.image (start e id) e.shared ts = some (s,g) ∧
      HeapPrefix s issued ∧ HeapUnwind s issued ∧
      Snapshot e.grants.transaction id (transcript e id ts) s g.2.2 ∧
      (∀ b x, s.result? = some (b,x) → Returned e.grants id issued x g)

/-- The coverage query checks this predicate on the prepared main graph. -/
def serviceCovered (graph : Core.Checked) : Bool :=
  (Compiler.Scheduler.assess graph).toOption.any (fun p => (Model.Scheduler.checkExecutable p).isOk)

/-- The scheduler keeps the original declarations, including each field's owner. -/
theorem assessed_declarations (assessed : Compiler.Scheduler.assess graph = .ok p) :
    p.symbols = graph.procs.toArray.map (·.decl) := by
  unfold Compiler.Scheduler.assess at assessed
  cases read : Frame.WordGraph.ofChecked graph <;> simp only [read, bind, Except.bind] at assessed
  · cases assessed
  unfold Model.Scheduler.infer at assessed
  split at assessed <;> cases assessed
  rfl

theorem assessed_main (covered : serviceCovered graph) :
    ∃ (p : Checked) (e : Executable p), Compiler.Scheduler.assess graph = .ok p ∧
      Model.Scheduler.checkExecutable p = .ok e ∧ ServiceSpec e := by
  cases h : Compiler.Scheduler.assess graph with
  | error _ => simp [serviceCovered, Except.toOption, h] at covered
  | ok p =>
    cases check : Model.Scheduler.checkExecutable p with
    | error _ => simp [serviceCovered, Except.toOption, h, check, Except.isOk, Except.toBool] at covered
    | ok e =>
      refine ⟨p,e,rfl,check,?_⟩
      intro id ts
      obtain ⟨s,g,ran,_,heap,unwind,exit⟩ := Model.Scheduler.executable_safe e id ts
      obtain ⟨_,_,same,tx⟩ := transaction_history e id ts
      change run runtime _ (start e id) _ _ = _ at ran
      rw [ran] at same
      cases same
      exact ⟨s,g,ran,heap,unwind,tx,fun b x result => (exit b x result).2⟩

end ViveProofs.Protocols
