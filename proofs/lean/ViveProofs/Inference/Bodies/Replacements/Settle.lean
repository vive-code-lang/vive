-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Observe

/-! Settling a batch learns pairs drawn from its recorded
    constraints. Every model of all deferred replacements
    satisfies the learned equations. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot watchReplacements settleReplacements learn)
open Discovery.Replacement (Edge)

structure Batch (allowed : Conversions.Heads) (q z : Snapshot old) (σ : Assignment) : Prop where
  progress : Progress allowed q z
  satisfies : Satisfied z σ
  deferred : z.deferred = q.deferred

theorem Batch.refl {q : Snapshot old} (h : Input allowed q) (m : Satisfied q σ) : Batch allowed q q σ :=
  ⟨.refl h,m,rfl⟩

theorem Batch.then (a : Batch allowed q z σ) (b : Batch allowed z v σ) : Batch allowed q v σ :=
  ⟨a.progress.then b.progress,b.satisfies,b.deferred.trans a.deferred⟩

theorem watching {q : Snapshot old} (h : Input allowed q) (m : Satisfied q σ) (xs : List Edge) :
    Batch allowed q (watchReplacements xs q).2 σ := by
  induction xs generalizing q with
  | nil => exact .refl h m
  | cons e xs ih =>
    obtain ⟨a,b⟩ := e
    let z := seen (seen q a) b
    have p : Batch allowed q z σ :=
      ⟨(progress h a).then (progress (progress h a).input b),preserved (preserved m a) b,rfl⟩
    unfold watchReplacements
    rw [List.forIn_cons]
    exact p.then (ih p.progress.input p.satisfies)

open PrivateInputs (deferredEdges finishScan)

theorem Batch.edges (h : Batch allowed q z σ) : deferredEdges z = deferredEdges q := by simp [deferredEdges,h.deferred]

theorem learning {q : Snapshot old} (h : Input allowed q) (m : Satisfied q σ) (e : Edge) (hit : e ∈ deferredEdges q) :
    Batch allowed q (learn e.1 e.2 q).2 σ := by
  obtain ⟨a,b⟩ := h.edges.all e hit
  have eq := ((satisfied_iff q σ).mp m).2 e hit
  refine ⟨h.after (Discovery.learn_establishes h.bounds _ _ a b).grows rfl,⟨?_,m.2⟩,rfl⟩
  rcases learn_correct q.forest _ _ h.bounds a b with ok | ⟨clash,_,_⟩
  · exact (ok.2.2 σ).mpr ⟨m.1,eq⟩
  · exact (clash σ m.1 eq).elim

private def selectPair (pred : Edge → Bool) (e : Edge) : PrivateInputs.Discover old Unit :=
  if pred e then learn e.1 e.2 else pure ()

private def picks (pred : Edge → Bool) (xs : List Edge) : PrivateInputs.Discover old Unit := do
  for e in xs do if pred e then learn e.1 e.2

private theorem step_pick (q : Snapshot old) (pred : Edge → Bool) (x : Edge) (xs : List Edge) :
    (picks pred (x::xs) q).2 = (picks pred xs (selectPair pred x q).2).2 := by
  unfold picks selectPair
  rw [List.forIn_cons]
  split <;> rfl

private theorem selected {q : Snapshot old} (h : Input allowed q) (m : Satisfied q σ)
    (xs : List Edge) (hits : xs ⊆ deferredEdges q) (pred : Edge → Bool) :
    Batch allowed q (picks pred xs q).2 σ := by
  induction xs generalizing q with
  | nil => exact .refl h m
  | cons x xs ih =>
    rw [step_pick]
    let z := (selectPair pred x q).2
    have first : Batch allowed q z σ := by
      unfold z selectPair
      split
      · exact learning h m x (hits (.head _))
      · exact .refl h m
    exact first.then (ih first.progress.input first.satisfies (by rw [first.edges]; exact fun _ v => hits (.tail _ v)))

private theorem settle {q : Snapshot old} (h : Input allowed q) (m : Satisfied q σ) (xs : List Edge)
    (hits : xs ⊆ deferredEdges q) : Batch allowed q (settleReplacements xs q).2 σ := by
  let accept := PrivateInputs.scalarPair q.types (PrivateInputs.replacementTypes q.forest xs)
  have r := selected h m xs hits accept
  change Batch allowed q ((if xs.any (PrivateInputs.touchesScalar q.types q.forest) then picks accept xs else pure ()) q).2 σ
  split
  · exact r
  · exact .refl h m

theorem batch {q : Snapshot old} (h : Input allowed q) (m : Satisfied q σ) : Batch allowed q (finishScan q) σ := by
  unfold finishScan
  split
  · exact .refl h m
  · have a := watching h m (edges q (current q))
    dsimp only
    split
    · exact a.then (settle a.progress.input a.satisfies (deferredEdges q) (by rw [a.edges]; exact fun _ k => k))
    · exact a

end ViveProofs.Inference.Bodies.Replacements
