-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.States
import ViveProofs.Renderer.Control.Program
import ViveProofs.Renderer.Profiles.Effects
import ViveProofs.Renderer.Profiles.Steps

/-! Calling corresponding definitions through the visible parameters.
    Both functions send identical external requests. A local call
    allocates the callee's private cells and keeps them private
    across the return to either continuation. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Vive.C.Scalar.Scoped (frame View)
open Profiles (invoke internal external)
variable {h c : Worker} {root : View} {site : Invocation} {store : Store} {cur outer : Exit}

abbrev Joint (offer : Providers) (root : View) := Profiles.Joint (Related offer root)
abbrev Macro (offer : Providers) (root : View) := Profiles.Macro (Related offer root)

private theorem ask (local_ : Worker.resolve xs site.symbol = none) (units : Units xs ys) (p : Pair h c (providers xs)) (stack : Parents (providers xs) root (frame h c) cs hs)
    (args : (frame h c).Args site.args) (ok : Receipt p.plan site h.address store) :
    Joint (providers xs) root (invoke ys c (p.plan.layout.call site) ((frame h c).cut store) cs)
      (invoke xs h site store hs) := by
  simp only [invoke,Control.symbol,← Profiles.foreign units,Control.entering]
  cases resolved : Foreign.resolve xs site.symbol with
  | none => exact .pure .undefined
  | some f =>
    have receives : site.enter f.params (fun _ => none) c.address ((frame h c).cut store) =
        site.enter f.params (fun _ => none) h.address store := Scoped.opening args
    simp only [receives]
    cases site.enter f.params (fun _ => none) h.address store with
    | none => exact .pure .undefined
    | some ps =>
      simp only []
      cases query : f.request ps with
      | none => exact .pure .undefined
      | some req =>
        refine .query rfl rfl (fun r => ?_)
        dsimp only
        cases filled : req.release r with
        | none => exact .undefined
        | some child =>
          have supply := supplies_provider local_ resolved query filled
          exact resumed p (ok _ _ (by rw [p.providers]; exact supply)) stack (Scoped.external args)

private theorem openFrame (p : Pair h c (providers xs)) (kids : Pair lh lc (providers xs)) (parents : Parents (providers xs) root (frame h c) cs hs)
    (args : (frame h c).Args site.args) (ok : Receipt p.plan site h.address store)
    (hot : Worker.resolve xs site.symbol = some lh) (cold : Worker.resolve ys site.symbol = some lc) :
    Related (providers xs) root (Program.enter ys (p.plan.layout.call site) c ((frame h c).cut store) cs)
      (Program.enter xs site h store hs) := by
  have receives : site.enter lc.params (lc.storage []) c.address ((frame h c).cut store) =
      (site.enter lh.params (lh.storage []) h.address store).map (frame lh lc).cut := Scoped.incoming kids.extends_ args
  simp only [Program.enter,Program.enterWith,Control.symbol,hot,cold,Control.entering,receives]
  cases got : site.enter lh.params (lh.storage []) h.address store with
  | none => exact .undefined
  | some child =>
    have arity : site.args.length = lc.params.length := by rw [(Peeling.transfer got).arity,kids.extends_.1]
    have shared : Shared (frame lh lc) site := fun i hi => Scoped.parameter i (arity ▸ hi)
    have keep (ok_ : Bool) (t : Store) := ok ok_ t (by rw [p.providers]; exact supplies_worker hot)
    exact frames kids (.waiting p args shared keep parents) (received kids got)

theorem meets (units : Units xs ys) (p : Pair h c (providers xs)) (stack : Parents (providers xs) root (frame h c) cs hs)
    (same : outer.store = (frame h c).cut cur.store)
    (args : (frame h c).Args site.args) (ok : Receipt p.plan site h.address cur.store)
    (left : h.fetch cur.label = some (.call site))
    (right : c.fetch outer.label = some (.call (p.plan.layout.call site))) :
    Joint (providers xs) root (Foreign.effect ys c outer cs) (Foreign.effect xs h cur hs) := by
  have matched_ := Profiles.resolver units site.symbol
  generalize a : Worker.resolve xs site.symbol = lhs at matched_
  generalize b : Worker.resolve ys site.symbol = rhs at matched_
  cases matched_ with
  | absent =>
    rw [external left a,external right b,same]
    exact ask a units p stack args ok
  | present child =>
    rw [internal left a,internal right b,same]
    exact .pure (openFrame p child stack args ok a b)

end ViveProofs.Renderer.Motion
