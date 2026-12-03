-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Solver
import ViveProofs.Inference.Traversal

/-! Checking a private contract reads known types. Lookup compresses
    paths while preserving every answer. The checks can therefore be
    specified using just the type environment and the initial answers. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads reads_bind)
open Traversal (sequence)

structure Facts where
  env : TypeEnv
  type : Var → Option Ty

def facts (q : Problem) : Facts := ⟨q.env, fun i => (q.store.typeOf i).1⟩

structure Decides (action : Solve α) (statement : Facts → α → Prop) : Prop where
  answer : ∀ q a, (∃ z, Reads action q a z) ↔ statement (facts q) a
  same : ∀ {q a z}, Reads action q a z → facts z = facts q

theorem Decides.pure (a : α) : Decides (pure a) (fun _ b => a = b) :=
  ⟨by simp, fun h => by cases h; rfl⟩

theorem Decides.congr (h : Decides action rule) (eqv : ∀ f a, rule f a ↔ target f a) : Decides action target :=
  ⟨fun q a => (h.answer q a).trans (eqv _ a), h.same⟩

theorem Decides.bind {b : α → Solve β} {u : Facts → α → β → Prop} (h : Decides a r)
    (next : ∀ x, Decides (b x) (fun f => u f x)) : Decides (a >>= b) (fun f y => ∃ x, r f x ∧ u f x y) := by
  refine ⟨?_, ?_⟩
  · intro q y
    constructor
    · rintro ⟨z, ok⟩
      obtain ⟨x, v, read, more⟩ := (reads_bind ..).mp ok
      have t := ((next x).answer v y).mp ⟨z, more⟩
      rw [h.same read] at t
      exact ⟨x, (h.answer ..).mp ⟨v, read⟩, t⟩
    · rintro ⟨x, val, more⟩
      obtain ⟨v, read⟩ := (h.answer q x).mpr val
      rw [← h.same read] at more
      obtain ⟨z, done_⟩ := ((next x).answer v y).mpr more
      exact ⟨z, (reads_bind ..).mpr ⟨x,v,read,done_⟩⟩
  · intro q y z read
    obtain ⟨x, _, one, two⟩ := (reads_bind ..).mp read
    exact ((next x).same two).trans (h.same one)

theorem Decides.env {b : TypeEnv → Solve α} {u : TypeEnv → Facts → α → Prop}
    (h : ∀ env, Decides (b env) (u env)) : Decides (get >>= fun q => b q.env) (fun f => u f.env f) :=
  ⟨fun q a => (h q.env).answer q a, fun {q _ _} read => (h q.env).same read⟩

private theorem compressed (q : Problem) (i : Var) : facts {q with store := (q.store.typeOf i).2} = facts q := by
  unfold facts
  congr 1
  funext j
  let s := (q.store.typeOf i).2
  have forward := Retains.typeOf q.store i
  have back : Retains s q.store := fun σ sat => ((q.store.forest.find i).preserves.models σ).mpr sat
  change (s.typeOf j).1 = (q.store.typeOf j).1
  cases h : (q.store.typeOf j).1 with
  | some _ => exact forward.known h
  | none =>
    cases e : (s.typeOf j).1 with
    | none => rfl
    | some _ => cases h.symm.trans (back.known e)

theorem Decides.known (site i msg) : Decides (known site i msg) (fun f t => f.type i = some t) := by
  refine ⟨by simp [known_reads, facts], ?_⟩
  intro q t z h
  rw [← ((known_reads ..).mp h).2]
  exact compressed q i

abbrev Tests (check : Solve Unit) (statement : Facts → Prop) := Decides check (fun f _ => statement f)

theorem Tests.trivial : Tests (pure ()) (fun _ => True) := (Decides.pure ()).congr (by simp)

theorem Tests.then (h : Tests a u) (k : Tests b v) : Tests (a >>= fun _ => b) (fun f => u f ∧ v f) :=
  (h.bind (u := fun f _ _ => v f) (fun _ => k)).congr (by simp)

theorem Tests.when (enabled : Prop) [Decidable enabled] (h : Tests a u) :
    Tests (if enabled then a else pure ()) (fun f => enabled → u f) := by
  by_cases b : enabled
  · rw [if_pos b]
    exact h.congr (by simp [b])
  · rw [if_neg b]
    exact Tests.trivial.congr (by simp [b])

theorem Tests.require (enabled : Prop) [Decidable enabled] (site code msg) :
    Tests (if enabled then pure () else atSite site code msg) (fun _ => enabled) := by
  by_cases b : enabled
  · rw [if_pos b]
    exact Tests.trivial.congr (by simp [b])
  · rw [if_neg b]
    refine ⟨?_, fun read => by cases read⟩
    intro q a
    constructor
    · rintro ⟨z, read⟩
      cases read
    · exact fun h => (b h).elim

theorem Tests.series {act : α → Solve Unit} {rule : α → Facts → Prop}
    (tests : ∀ a, Tests (act a) (rule a)) (xs : List α) :
    Tests (sequence act xs) (fun f => ∀ a ∈ xs, rule a f) := by
  induction xs with
  | nil => exact Tests.trivial.congr (by simp)
  | cons a xs ih => exact ((tests a).then ih).congr (by simp)

end ViveProofs.Inference.Persistence
