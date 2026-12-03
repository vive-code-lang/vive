-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority
import ViveProofs.Protocols.Transaction

/-! VC-009 and VC-010. Apply the independent delivery and settlement
    specification to the actual selected commands of the mixed Reference
    scheduler. The scheduler may run other instructions, make recursive
    calls, launch workers or consult a provider between two commands. -/
namespace ViveProofs.Protocols.Reference

open Vive
open Core.Reference.Interleaving.Authority (Plan Action Trace Seen boot Path Retired)
open Core.Reference.Scheduler (Task World)
open Runtime.Service (Grants)
variable {id : Nat} {p : Core.Checked}

def mark (cmd : Action) : Option Mark := observe cmd.op cmd.held cmd.event

def journal (cmds : List Action) : List Mark := cmds.filterMap mark

private theorem extend (initial : Journal id seen g.2.2) (step : Seen (some cmd) g h)
    (safe : ProtocolLibrary.World id h.2.2) : Journal id (seen ++ (mark cmd).toList) h.2.2 := by
  cases step with
  | wait raw => exact initial.wait raw safe
  | next raw => exact initial.next raw safe

private theorem recorded (path : Trace id g cmds final) (initial : Journal id seen g.2.2) :
    Journal id (seen ++ journal cmds) final.2.2 := by
  induction path generalizing seen with
  | empty => simpa [journal] using initial
  | @step g cmd _ rest _ _ act path ih =>
    have result := ih (extend initial act path.first.2.2)
    cases h : mark cmd <;> simpa [journal, h, List.append_assoc] using result

/-- A service prefix preserves the issued journal, including a delivered
    command still waiting for its receipt. On either ordinary return the
    granted protocol is retired. -/
structure Snapshot (grants : Grants) (id : Nat) (events : List Mark)
    (task : Task) (g : Standard.Shared 3) : Prop where
  seen : Journal id events g.2.2
  absent : grants.transaction = false → events = []
  terminal : ∀ {ok slots x banks}, task = .returned (.returned ok slots) x banks →
    Retired grants id x g ∧ (grants.transaction → Complete id events)

/-- One path may vary the cancellation, delivery and acknowledgment
    inputs at each turn, with any number of intervening calls, forks,
    provider replies or waits. Terminal effects here refer to the
    transaction library's authoritative reconciliation model. -/
theorem mixed_history (plan : Plan p) (entry : Compiler.Service.entry p = .ok (q,g))
    (path : Path p (boot q args g mem id).1 (boot q args g mem id).2 actions t w) :
    Snapshot g id (journal actions) t w.protocols := by
  have e := Core.Reference.Interleaving.Authority.entry_spec entry
  obtain ⟨ready,trace,change⟩ := Core.Reference.Interleaving.Authority.after_path plan e.member e.fresh mem args id path
  have log : Journal id (journal actions) w.protocols.2.2 := recorded trace .pending
  refine ⟨log,?_,?_⟩
  · intro absent
    have act := change.2.2
    change (Frame.model (ProtocolLibrary.model id)).acts
      (Runtime.Service.granted g.transaction true) {} w.protocols.2.2 at act
    rw [absent] at act
    exact log.empty act.symm
  · intro ok slots x banks returned
    rw [returned] at ready
    have fin := e.retired ready trace.world
    refine ⟨fin,fun grant => log.complete ?_⟩
    simpa only [grant,↓reduceIte] using fin.transaction

theorem receipt_after_lost_ack (plan : Plan p) (entry : Compiler.Service.entry p = .ok (q,g))
    (path : Path p (boot q args g mem id).1 (boot q args g mem id).2 xs t w)
    (lost : Mark.delivered false ∈ journal xs)
    (continuation : Path p t w ys (.returned (.returned ok slots) held banks) v) :
    journal (xs ++ ys) = [.delivered false, .settled id .applied] ∧
      v.protocols.2.2 = ⟨1,[⟨id,.finish⟩]⟩ := by
  have view := mixed_history plan entry (path.append continuation)
  have seen : Mark.delivered false ∈ journal (xs ++ ys) := by
    unfold journal
    rw [List.filterMap_append]
    exact List.mem_append_left _ lost
  have grant : g.transaction = true := by
    cases h : g.transaction with
    | false => simp [view.absent h] at seen
    | true => rfl
  exact view.seen.after_loss seen ((view.terminal rfl).2 grant)

end ViveProofs.Protocols.Reference
