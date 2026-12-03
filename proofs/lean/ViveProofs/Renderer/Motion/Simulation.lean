-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Effects

/-! One ordinary C block is matched either by a direct hot block
    or by a pure initialization followed by a matched hot block.
    The additional step never issues a request or terminates. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Vive.C.Scalar.Scoped (frame View)
open Profiles (return_ missing progressed transfer_)
variable {h c : Worker} {root : View} {cur outer : Exit}

private theorem related (p : Pair h c) (stack : Parents root (frame h c) cs hs)
    (flow : Flow p.plan (frame h c) x y) : Joint root (progressed c cs y) (progressed h hs x) := by
  cases flow with
  | missing => exact .pure .undefined
  | next ready => exact .pure (.active p ready stack)

private theorem synchronized (units : Units xs ys) (p : Pair h c) (stack : Parents root (frame h c) cs hs)
    (same : outer.store = (frame h c).cut cur.store) (matched : Blocks p.plan (frame h c) cur.store raw dest)
    (hot : h.fetch cur.label = some raw) (cold : c.fetch outer.label = some dest) :
    Joint root (Foreign.effect ys c outer cs) (Foreign.effect xs h cur hs) := by
  cases matched with
  | ret =>
    rw [return_ hot,return_ cold,same]
    exact .pure (returns stack _ _)
  | call borrowed ready => exact meets units p stack same borrowed ready hot cold
  | transfer flow =>
    rw [transfer_ hot,transfer_ cold,same]
    exact related p stack flow

theorem paired (units : Units xs ys) (p : Pair h c) (stack : Parents root (frame h c) cs hs)
    (live : Holds p cur) :
    Macro root xs (Foreign.effect ys c (atPoint p cur) cs) (Foreign.effect xs h cur hs) := by
  cases hot : h.fetch cur.label with
  | none =>
    have absent := p.absent _ hot
    change c.fetch (atPoint p cur).label = none at absent
    rw [missing hot,missing absent]
    exact .once (.pure .undefined)
  | some raw =>
    obtain ⟨dest,cold,rule⟩ := p.checked _ _ hot
    change c.fetch (atPoint p cur).label = some _ at cold
    cases rule with
    | usual hit => exact .once (synchronized units p stack rfl (aligns hit live) hot cold)
    | @setup next acts _ check read hit =>
      obtain ⟨t,eq,ready,ran⟩ := batch (next := next) check (hidden p) live
      change (Fragment.mk [] acts next).exec h.address _ = _ at ran
      rw [transfer_ hot,ran]
      apply Profiles.Macro.twice
      exact synchronized units p stack eq.symm (aligns hit ready) read cold

theorem system (u : Units xs ys) : Profiles.System (Related root) root.cut ys xs := by
  refine ⟨.undefined,?_⟩
  intro a b rel
  cases rel with
  | done => exact .done
  | undefined => exact .stuck
  | active p held stack => exact .active (paired u p stack held)

end ViveProofs.Renderer.Motion
