-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Effects
import ViveProofs.Renderer.Peeling.Provider

/-! One ordinary C block is matched either by a direct hot block
    or by a pure initialization followed by a matched hot block.
    The additional step never issues a request or terminates. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Vive.C.Scalar.Scoped (frame View)
open Profiles (return_ missing progressed transfer_)
variable {h c : Worker} {root : View} {cur outer : Exit}

private theorem related (p : Pair h c (providers xs)) (stack : Parents (providers xs) root (frame h c) cs hs)
    (flow : Flow p.plan (frame h c) x y) : Joint (providers xs) root (progressed c cs y) (progressed h hs x) := by
  cases flow with
  | missing => exact .pure .undefined
  | next ready => exact .pure (.active p ready stack)

private theorem synchronized (units : Units xs ys) (p : Pair h c (providers xs)) (stack : Parents (providers xs) root (frame h c) cs hs)
    (same : outer.store = (frame h c).cut cur.store) (matched : Blocks p.plan (frame h c) cur.store raw dest)
    (hot : h.fetch cur.label = some raw) (cold : c.fetch outer.label = some dest) :
    Joint (providers xs) root (Foreign.effect ys c outer cs) (Foreign.effect xs h cur hs) := by
  cases matched with
  | ret =>
    rw [return_ hot,return_ cold,same]
    exact .pure (returns stack _ _)
  | call borrowed ready => exact meets units p stack same borrowed ready hot cold
  | transfer flow =>
    rw [transfer_ hot,transfer_ cold,same]
    exact related p stack flow

theorem paired (units : Units xs ys) (p : Pair h c (providers xs)) (stack : Parents (providers xs) root (frame h c) cs hs)
    (typed : Peeling.Declared h cur.store) (live : Holds p cur) :
    Macro (providers xs) root xs (Foreign.effect ys c (atPoint p cur) cs) (Foreign.effect xs h cur hs) := by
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
    | dead bad => have yes := live.reachable; rw [bad] at yes; cases yes
    | usual hit => exact .once (synchronized units p stack rfl (aligns hit typed live) hot cold)
    | @setup next acts check edges steps =>
      obtain ⟨out,eq,ready,ran⟩ := prepare check edges (hidden p) live
      change (fragment acts next).exec h.address _ = _ at ran
      have after_ : Peeling.Declared h out.store := (Peeling.types ran).trans typed
      rw [transfer_ hot,ran]
      apply Profiles.Macro.twice
      have hit := steps _ (Peeling.edge ran)
      unfold Plan.follows at hit
      cases read : h.fetch out.label <;> simp only [read] at hit
      exact synchronized units p stack eq.symm (aligns hit after_ ready) read cold

abbrev Coupled (offer : Providers) (root : View) (cold hot : Program.State) := Related offer root cold hot ∧ Peeling.Typed hot

private theorem enriched (ok : Peeling.Ready b) (rel : Joint (providers xs) root a b) : Profiles.Joint (Coupled (providers xs) root) a b := by
  cases rel with
  | pure pair => exact .pure ⟨pair,ok⟩
  | query name args replies => exact .query name args (fun r => ⟨replies r,ok r⟩)

private theorem strengthened (ok : Peeling.Ready b) (rel : Macro (providers xs) root xs a b) :
    Profiles.Macro (Coupled (providers xs) root) xs a b := by
  cases rel with
  | once sync => exact .once (enriched ok sync)
  | twice sync => exact .twice (enriched (Peeling.ready ok) sync)

theorem system (u : Units xs ys) : Profiles.System (Coupled (providers xs) root) root.cut ys xs := by
  refine ⟨⟨.undefined,.intro⟩,?_⟩
  rintro a b ⟨rel,typed⟩
  cases rel with
  | done => exact .done
  | undefined => exact .stuck
  | active p held stack => exact .active (strengthened (Peeling.ready typed) (paired u p stack typed.1 held))

end ViveProofs.Renderer.Motion
