-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Terms

/-! The deferred replacement queue only observes existing
    slots and joins classes. Scanning these edges preserves
    the source of each concrete anchor. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot Agenda Discover)

theorem Keeps.list {act : α → β → Discover old (ForInStep β)} (xs : List α)
    (k : ∀ x y, Keeps p lang (act x y)) (seed : β) : Keeps p lang (forIn xs seed act) := by
  induction xs generalizing seed with
  | nil => exact Keeps.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Keeps.bind (k x seed)
    intro b
    cases b with
    | done a => exact Keeps.pure a
    | yield a => exact ih a

theorem Keeps.learn (a b : Var) : Keeps p lang (PrivateInputs.learn (old := old) a b) := fun _ h => ⟨h.types.learn a b,h.language⟩
theorem Keeps.observe (i : Var) : Keeps p lang (PrivateInputs.observe (old := old) i) := fun _ h => ⟨h.types.find i,h.language⟩

private theorem watch (edges) : Keeps p lang (PrivateInputs.watchReplacements (old := old) edges) := by
  unfold PrivateInputs.watchReplacements
  apply Keeps.bind
  · apply Keeps.list
    rintro ⟨a,b⟩ _
    have x := Keeps.observe (old := old) (p := p) (lang := lang) a
    have y := Keeps.observe (old := old) (p := p) (lang := lang) b
    probe_inside
  · exact fun _ => Keeps.pure _

private theorem settle (edges) : Keeps p lang (PrivateInputs.settleReplacements (old := old) edges) := by
  unfold PrivateInputs.settleReplacements
  apply Keeps.bind Keeps.get
  intro q
  dsimp only
  split
  · apply Keeps.bind
    · apply Keeps.list
      rintro ⟨a,b⟩ _
      have x := Keeps.learn (old := old) (p := p) (lang := lang) a b
      probe_inside
    · exact fun _ => Keeps.pure _
  · exact Keeps.pure _

theorem finish_scan {q : Snapshot old} (init : Inside p lang q) : Inside p lang (PrivateInputs.finishScan q) := by
  unfold PrivateInputs.finishScan
  dsimp only
  split
  · exact init
  have ok := watch (q.deferred.getD q.pending.queue.current []) q init
  split
  · exact settle _ _ ok
  · exact ok

end ViveProofs.Inference.Bodies.Checking
