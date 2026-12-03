-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Models
import ViveProofs.Inference.Discovery.Conditional.Progress

/-! A scan applies all enabled constraints and records readers on
    the other slots. Composing two scans may enable more clauses
    before the second action starts. Every closed set of assignments
    survives this interleaving with the same original slot values. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Watching (typeAt PendingAt)

structure Step (n : Nat) (before after : Snapshot old) (cs : Clauses) : Prop where
  extent : n ≤ width before
  scope : Scoped n cs
  growth : Growth before after
  extend : ∀ p, Embeds n p before.forest → Holds p cs → Embeds n p after.forest
  accepted : ∀ p, ExistsModel p → Embeds n p before.forest → Holds p cs → Watching.Ready n before.forest before.pending.queue →
    Done after.forest after.pending.queue before.pending.queue.current cs

theorem Step.size (h : Step n q z cs) : n ≤ width z := Nat.le_trans h.extent h.growth.size

theorem Step.then (h : Step n q z cs) (k : Step n z w ds) : Step n q w (cs ++ ds) := by
  refine ⟨h.extent,scoped_append.mpr ⟨h.scope,k.scope⟩,h.growth.then k.growth,?_,?_⟩
  · intro p model all
    obtain ⟨one,two⟩ := holds_append.mp all
    exact k.extend _ (h.extend _ model one) two
  · intro p possible model all ready
    obtain ⟨one,two⟩ := holds_append.mp all
    have done_ := h.accepted _ possible model one ready
    have input := h.growth.tracking.ready h.extent ready
    have more := k.accepted _ possible (h.extend _ model one) two input
    rw [h.growth.tracking.current] at more
    exact done_append.mpr ⟨done_.later k.growth input.flags k.extent h.scope,more⟩

def Listening (n : Nat) (q z : Snapshot old) (cs : Clauses) :=
  Watching.Ready n q.forest q.pending.queue → ∀ i law, Clause.read i law ∈ cs → typeAt q.forest i = none →
    PendingAt z.forest z.pending.queue i q.pending.queue.current

theorem Step.active {q z : Snapshot old} (size : n ≤ width q) (scope : Scoped n cs)
    (action : Establishes q z (Enabled q.forest cs)) (listen : Listening n q z cs) : Step n q z cs := by
  refine ⟨size,scope,action.grows,fun _ h ok => h.advance scope ok size action,?_⟩
  intro p witness h ok ready c seen
  have sent := action.sound (h.possible ok scope witness)
  cases c with
  | fact law => exact fun σ fit => sent σ fit _ seen
  | read i law =>
    cases current : typeAt q.forest i with
    | none => exact .inl (listen ready _ _ seen current)
    | some ty =>
      exact .inr ⟨ty,Watching.known_later action.grows.retains current,fun σ fit => sent σ fit _ seen ty current⟩

theorem Step.fact {q z : Snapshot old} (size : n ≤ width q) (stable : Captures n p) (h : Establishes q z p) :
    Step n q z [.fact p] := by
  refine .active size (by simp [Scoped,Clause.scoped,stable]) ?_ (by simp [Listening])
  exact h.congr (by simp [Enabled,Clause.enabled])

theorem Step.read {q z : Snapshot old} {law : Ty → Meaning} (size : n ≤ width q) (bound : i < n)
    (stable : ∀ ty, Captures n (law ty))
    (h : Establishes q z (fun σ => ∀ ty, typeAt q.forest i = some ty → law ty σ))
    (wait_ : Watching.Ready n q.forest q.pending.queue → typeAt q.forest i = none →
      PendingAt z.forest z.pending.queue i q.pending.queue.current) : Step n q z [.read i law] := by
  refine .active size (by simp [Scoped,Clause.scoped,stable,bound]) ?_ ?_
  · exact h.congr (by simp [Enabled,Clause.enabled])
  · simpa [Listening] using wait_

theorem Step.empty {q z : Snapshot old} (size : n ≤ width q) (h : Establishes q z (fun _ => True)) : Step n q z [] :=
  .active size (by simp [Scoped]) (h.congr (by simp [Enabled])) (by simp [Listening])

theorem Step.skip {q : Snapshot old} (size : n ≤ width q) (ok : bounded q) : Step n q q [] :=
  .empty size (.trivial ok)

theorem Step.locals (h : Step n q z cs) (names : Std.HashMap String Var) : Step n q {z with locals := names} cs :=
  let k := h.growth
  ⟨h.extent,h.scope,⟨k.language,k.size,k.bounded,k.replacements,k.tracking.replace rfl rfl,k.retains⟩,h.extend,h.accepted⟩

end ViveProofs.Inference.Discovery.Conditional
