-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.States
import ViveProofs.Renderer.Peeling.Blocks
import ViveProofs.Renderer.Profiles.Steps
import ViveProofs.Renderer.Profiles.Effects

/-! Corresponding call sites either enter matching local frames
    or issue the same external request. Each possible reply resumes
    the pending transfer in a pair of related states. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
open Foreign (Query BlockEffect)
variable {h c : Worker} {cur : Exit} {site : Invocation}

abbrev Joint := Profiles.Joint Related
abbrev Macro := Profiles.Macro Related
open Profiles (return_ internal invoke external)

private theorem ask (units : Units xs ys) (p : Pair h c) (stack : Parents hs cs) (ok : Receipt p.plan site h.address store) :
    Joint (invoke xs h site store hs) (invoke ys c ((coord p.plan).call site) store cs) := by
  simp only [invoke,Control.symbol,← foreign units,address p,Control.entering]
  cases Foreign.resolve xs site.symbol with
  | none => exact .pure .undefined
  | some f =>
    simp only []
    cases site.enter f.params (fun _ => none) h.address store with
    | none => exact .pure .undefined
    | some ps =>
      simp only []
      cases f.request ps with
      | none => exact .pure .undefined
      | some req =>
        refine .query rfl rfl (fun r => ?_)
        dsimp only
        cases req.release r with
        | none => exact .undefined
        | some child => exact resumed p ok stack

private theorem openFrame (parents : Parents hs cs) (p : Pair h c)
    (receipt : Receipt p.plan site h.address store) (kids : Pair lh lc)
    (call₁ : Worker.resolve xs site.symbol = some lh) (call₂ : Worker.resolve ys site.symbol = some lc) :
    Related (Program.enter xs site h store hs) (Program.enter ys ((coord p.plan).call site) c store cs) := by
  simp only [Program.enter, Program.enterWith, Control.symbol,call₁,call₂,address p,cells kids,← kids.params,Control.entering]
  cases site.enter lh.params (lh.storage []) h.address store with
  | none => exact .undefined
  | some child => exact frames kids (.waiting p receipt parents) child

theorem meets (units : Units xs ys) (p : Pair h c) (stack : Parents hs cs)
    (ok : Receipt p.plan site h.address cur.store) (left : h.fetch cur.label = some (.call site))
    (right : c.fetch (p.plan.label cur.label) = some (.call ((coord p.plan).call site))) :
    Joint (Foreign.effect xs h cur hs) (Foreign.effect ys c ((coord p.plan).exit cur) cs) := by
  change c.fetch ((coord p.plan).exit cur).label = some _ at right
  have matched_ := resolver units site.symbol
  generalize a : Worker.resolve xs site.symbol = lhs at matched_
  generalize b : Worker.resolve ys site.symbol = rhs at matched_
  cases matched_ with
  | absent =>
    rw [external left a,external right b]
    exact ask units p stack ok
  | present child =>
    rw [internal left a,internal right b]
    exact .pure (openFrame stack p ok child a b)

theorem closes (parents : Parents hs cs) (p : Pair h c)
    (left : h.fetch cur.label = some (.ret flag)) (right : c.fetch (p.plan.label cur.label) = some (.ret flag)) :
    Joint (Foreign.effect xs h cur hs) (Foreign.effect ys c ((coord p.plan).exit cur) cs) := by
  change c.fetch ((coord p.plan).exit cur).label = some _ at right
  rw [return_ left,return_ right]
  exact .pure (returns parents flag cur.store)

end ViveProofs.Renderer.Peeling
