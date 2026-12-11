-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Compiler.ProofReport.Fields
import Vive.Core.Reference.Interleaving.WorkerService

/-! Report service of a live worker separately from the existence
    of a transition. A wait can itself be a valid transition. -/
namespace Vive.Compiler.Coverage.WorkerService
open Core ProofReport
open JsonOutput (Value encode object)
open Reference.Interleaving.WorkerService (Profile Plan Stranded)

private def details (result : Value) (model : String) (fields : List (String × Value) := []) :=
  withField result "service" (object (("model",encode model)::fields))

def active : Reference.Scheduler.Task → List Value
  | .active a =>
    let f := a.frame
    let line := f.proc.decl.body[f.pc]?
    [object [("procedure",encode f.proc.decl.name),("pc",encode f.pc),
      ("location",encode (line.map (·.location))),("instruction",encode (line.map (·.words)))]]
  | .joining _ _ _ l r => active l ++ active r
  | .returned .. => []

def refutation (w : Stranded p name) : Value :=
  let ns := "Vive.Core.Reference.Interleaving.WorkerService.Stranded."
  let result := refuted [ns ++ "fixed",ns ++ "extends",ns ++ "exhausted"]
    [s!"After {w.turns} stock turns every priority selects an internal wait",
     "Every later schedule preserves the stranded task, memory, banks and protocol state",
     "Every stock fuel budget produces the instruction exhaustion diagnostic"]
    ["This execution starts with the service's vacant arguments, literal regions, default options and default allocation policy"]
  details result "stranded" [("stockTurns",encode w.turns),("blockedWorkers",encode (active w.task))]

def success (plan : Plan p name) : Value :=
  let proof := "ViveProofs.Concurrency.WorkerProgress."
  let names := [proof ++ "Plan.timely",proof ++ "Plan.recurrent"]
  let claims := ["From a live task tree at depth d, the stock scheduler takes its first non-waiting turn within 2^d ticks",
    "Every recurrent choice of priorities eventually selects a non-waiting turn",
    "Each preceding wait preserves the whole task tree, memory, physical banks and protocol state"]
  let inputs := ["Declared entry types, occupancy and initial grants, with any required destination tickets and storage funding"]
  let effects := ["Replies in the prefix respect declared resource identities, attempted interactions, typed staging and asset transfers",
    "The model starts with empty synchronization resources. Polls preserve those resources while suspended and answer whenever the requested interaction is enabled"]
  let extra := ["Each listed unannotated provider answers or refuses on a poll and preserves the modeled synchronization resources"]
  match plan.conditions with
  | .builtin _ enabled =>
    let kind := match enabled with | .direct _ => "direct" | .network _ => "communicating"
    details (proved ((proof ++ "Plan.autonomous") :: names) claims inputs) kind
  | .shared .. =>
    let cell := "ViveProofs.Concurrency.Locking.Cells.Plan."
    details (conditional (names ++ [cell ++ "accounts",cell ++ "released"])
      (claims ++ ["A completed worker entry has no held shared cells"])
      (inputs ++ ["The shared bank starts with no held cells. Replies implement typed descriptor and asset transfers",
        "Polls supply a conforming reply or wait on the specific held cell requested by an acquisition"])) "shared"
  | .provider [] none _ => details (conditional names claims (inputs ++ effects)) "declared"
  | .provider assumed none _ =>
    details (conditional (names ++ ["ViveProofs.Concurrency.Blocking.responsive_iff"]) claims (inputs ++ effects ++ extra))
      "supplemented" [("providers",encode assumed)]
  | .provider assumed (some carried) _ =>
    details (conditional (names ++ [proof ++ "requires_of_transfers"]) claims
      (inputs ++ effects ++ (if assumed.isEmpty then [] else extra) ++
        ["The mailboxes start empty. A successful receive delivers the exact buffer published by the sender at that handle"]))
      "delegated" [("providers",encode assumed),("payloads",encode (carried.map Prod.fst))]

def report (graph : Checked) (root : String) : Value :=
  match Reference.Interleaving.WorkerService.certify graph root with
  | .ok (.service plan) => success plan
  | .ok (.deadlock witness) => refutation witness
  | .error why => unsupported graph root none why

def strength : Reference.Interleaving.WorkerService.Verdict p name → String
  | .service c => if c.intrinsic then "proved" else "conditional"
  | .deadlock _ => "refuted"

theorem success_status (plan : Plan p name) :
    field? (success plan) "status" = some (encode (if plan.intrinsic then "proved" else "conditional")) := by
  obtain ⟨worker,mode⟩ := plan
  cases mode with
  | builtin | shared => rfl
  | provider names carry cert => cases names <;> cases carry <;> rfl

/-- A public verdict carries a worker service certificate or a
    reachable execution stuck at every future priority. -/
theorem evidence (seen : field? (report g n) "status" ≠ some (encode "unsupported")) :
    ∃ v, Reference.Interleaving.WorkerService.certify g n = .ok v ∧ field? (report g n) "status" = some (encode (strength v)) := by
  unfold report at seen ⊢
  cases h : Reference.Interleaving.WorkerService.certify g n with
  | error why => rw [h] at seen; exact (seen rfl).elim
  | ok v =>
    refine ⟨v,rfl,?_⟩
    cases v with
    | deadlock => rfl
    | service c => exact success_status c

private theorem certificate {status : String} (ok : field? (report g n) "status" = some (encode status))
    (known : status ≠ "unsupported") :
    ∃ v, Reference.Interleaving.WorkerService.certify g n = .ok v ∧ strength v = status := by
  obtain ⟨v,checked,exact_⟩ := evidence (g := g) (n := n) (fun e => known (Value.string.inj (Option.some.inj (ok.symm.trans e))))
  exact ⟨v,checked,Value.string.inj (Option.some.inj (exact_.symm.trans ok))⟩

theorem intrinsic (ok : field? (report g n) "status" = some (encode "proved")) :
    ∃ c, Reference.Interleaving.WorkerService.certify g n = .ok (.service c) ∧ c.intrinsic := by
  obtain ⟨v,checked,exact_⟩ := certificate ok (by decide)
  cases v with
  | deadlock => simp [strength] at exact_
  | service c =>
    refine ⟨c,checked,?_⟩
    by_cases h : c.intrinsic <;> simp [strength,h] at exact_ ⊢

theorem conditioned (ok : field? (report g n) "status" = some (encode "conditional")) :
    ∃ c, Reference.Interleaving.WorkerService.certify g n = .ok (.service c) ∧ ¬c.intrinsic := by
  obtain ⟨v,checked,exact_⟩ := certificate ok (by decide)
  cases v with
  | deadlock => simp [strength] at exact_
  | service c =>
    refine ⟨c,checked,?_⟩
    by_cases h : c.intrinsic <;> simp [strength,h] at exact_ ⊢

theorem stranded (ok : field? (report g n) "status" = some (encode "refuted")) :
    ∃ s, Reference.Interleaving.WorkerService.certify g n = .ok (.deadlock s) := by
  obtain ⟨v,checked,exact_⟩ := certificate ok (by decide)
  cases v with
  | deadlock => exact ⟨_,checked⟩
  | service c =>
    by_cases h : c.intrinsic <;> simp [strength,h] at exact_

end Vive.Compiler.Coverage.WorkerService
