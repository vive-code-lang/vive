-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Recount
import ViveProofs.Renderer.Views.Affine.Walk

/-! Once the guard captures the same value, using the original
    parameter to check the residual header preserves the traversal. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine
variable {p : Loop} {w : Worker} {s : Slots} {find : Program.Resolver}

theorem opening (q : p.count.get vars s = lim.get vars s) :
    p.toGuard.open? vars s = (p.recount lim).toGuard.open? vars s := by
  simp only [Guard.open?,Loop.recount,q]

private def reframe (lim : Limit) (r : Route find w p) : Route find w (p.recount lim) := ⟨r.pre,r.entry,r.code⟩

private theorem adjusted : route? find w (p.recount lim) = (route? find w p).map (reframe lim) := by
  let b := body? p w
  let start := b.getD p.fallback
  let q := seq? find w start p.body (w.blocks.length+1)
  change (q.bind fun code => some (Route.mk (p := p.recount lim) b.isSome start code)) =
    Option.map (reframe lim) (q.bind fun code => some (Route.mk b.isSome start code))
  cases q <;> rfl

private theorem loop (r : Route find w p) :
    (reframe lim r).walk host i s heap k = r.walk host i s heap k := by
  induction k generalizing i s heap with
  | zero => rfl
  | succ _ ih =>
    have same : (reframe lim r).begin host s heap i = r.begin host s heap i := rfl
    simp only [Route.walk,same,ih];rfl

theorem unchanged : (p.recount lim).run find w host f n = p.run find w host f n := by
  simp only [Loop.run,adjusted]
  cases route? find w p
  · rfl
  · exact loop _

end ViveProofs.Renderer.Views.Affine
