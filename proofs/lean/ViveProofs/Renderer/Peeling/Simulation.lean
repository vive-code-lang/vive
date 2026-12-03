-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Effects
import ViveProofs.Renderer.Peeling.Provider

/-! One hot block takes one ordinary step or two ordinary steps.
    The extra ordinary step is a pure backedge. Calls issue one
    identical request and preserve the suspended caller relation. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
open Foreign (BlockEffect)
variable {w h c : Worker} {cur : Exit}

open Profiles (progressed transfer_ missing)

private theorem related (p : Pair h c) (stack : Parents hs cs) (flow : Flow p.plan h.address x y) :
    Joint (progressed h hs x) (progressed c cs y) := by
  cases flow with
  | missing => exact .pure .undefined
  | next ready => exact .pure (.active p ready stack)

theorem paired (link : Units xs ys) (p : Pair h c) (stack : Parents hs cs)
    (type_ : Declared h cur.store) (held : Required p.plan h.address cur.label cur.store) :
    Macro ys (Foreign.effect xs h cur hs) (Foreign.effect ys c ((coord p.plan).exit cur) cs) := by
  cases read : h.fetch cur.label with
  | none =>
    have none_ := p.absent _ read
    change c.fetch ((coord p.plan).exit cur).label = none at none_
    rw [missing read,missing none_]
    exact .once (.pure .undefined)
  | some raw =>
    obtain ⟨logical,found,rule⟩ := p.checked _ _ read
    change c.fetch ((coord p.plan).exit cur).label = some _ at found
    cases blocks (ops := .specified) rule type_ held with
    | ret => exact .once (closes stack p read found)
    | call receive => exact .once (meets link p stack receive read found)
    | usual flow =>
      rw [transfer_ read,transfer_ found,address p]
      exact .once (related p stack flow)
    | @peel head _ _ jump_ finish =>
      rw [transfer_ read,transfer_ found,jump]
      apply Profiles.Macro.twice
      change Joint _ (Foreign.effect ys c ⟨head,cur.store⟩ cs)
      change c.fetch (Exit.mk head cur.store).label = some _ at jump_
      rw [transfer_ jump_,address p]
      exact related p stack finish

abbrev Coupled (hot cold : Program.State) := Typed hot ∧ Related hot cold

private theorem enriched (ok : Ready a) (rel : Joint a b) : Profiles.Joint Coupled a b := by
  cases rel with
  | pure pair => exact .pure ⟨ok,pair⟩
  | query name args replies => exact .query name args (fun r => ⟨ok r,replies r⟩)

private theorem strengthened (ok : Ready a) (rel : Macro ys a b) : Profiles.Macro Coupled ys a b := by
  cases rel with
  | once sync => exact .once (enriched ok sync)
  | twice sync => exact .twice (enriched ok sync)

theorem system (u : Units xs ys) : Profiles.System Coupled id xs ys := by
  refine ⟨⟨.intro,.undefined⟩,?_⟩
  rintro _ _ ⟨typed,rel⟩
  cases rel with
  | done => exact .done
  | undefined => exact .stuck
  | active p held stack => exact .active (strengthened (ready typed) (paired u p stack typed.1 held))

export Profiles (forward backward)

end ViveProofs.Renderer.Peeling
