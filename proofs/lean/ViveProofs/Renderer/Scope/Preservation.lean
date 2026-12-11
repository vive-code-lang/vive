-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Scope.Frames
import ViveProofs.Renderer.Scope.Actions
import Vive.C.Scalar.Worker.Body

/-! Enlarging the frame of a worker whose control and accesses stay
    in the original frame preserves its execution at every budget. -/
namespace ViveProofs.Renderer.Scoped
open Vive.C.Scalar Vive.C.Scalar.Scoped
variable {h c : Worker} {v : View}

def project (v : View) : Status → Status
  | .undefined => .undefined
  | .running x => .running (transferred v x)
  | .returned ok s => .returned ok (v.cut s)

abbrev Shared (v : View) (h c : Worker) :=
  c.fetch = h.fetch ∧ ∀ l b, h.fetch l = some b → v.Contains b

theorem step (common : Shared v h c) (cur : Exit) :
    c.step v.outer (transferred v cur) ops = project v (h.step v.inner cur ops) := by
  unfold Worker.step
  simp only [common.1,transferred]
  cases fetched : h.fetch cur.label with
  | none => rfl
  | some b =>
    cases b with
    | ret | call => rfl
    | transfer f =>
      simp only [flow (common.2 _ _ fetched)]
      cases f.exec v.inner cur.store ops <;> rfl

theorem run (common : Shared v h c) (cur : Exit) (n : Nat) :
    c.run v.outer n (transferred v cur) ops = project v (h.run v.inner n cur ops) := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih =>
    rw [Worker.run,Worker.run,step common]
    cases h.step v.inner cur ops <;> simp only [project]
    exact ih _

theorem worker (same : Extends h c) (entry : h.entry = c.entry)
    (common : Shared (frame h c) h c) (args : List Int) (n : Nat) :
    c.run c.address n ⟨c.entry,c.storage args⟩ ops =
      project (frame h c) (h.run h.address n ⟨h.entry,h.storage args⟩ ops) := by
  rw [←entry,←allocation same]
  exact run common ⟨h.entry,h.storage args⟩ n

end ViveProofs.Renderer.Scoped
