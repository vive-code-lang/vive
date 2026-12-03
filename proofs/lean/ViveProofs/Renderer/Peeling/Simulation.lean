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

private def progressed (w : Worker) (ps : List Program.Saved) (next : Option Exit) : BlockEffect :=
  .pure (match next with | none => .undefined | some s => .running w s ps)

private theorem transfer_ (site : w.fetch cur.label = some (.transfer f)) :
    Foreign.effect xs w cur ps = progressed w ps (f.exec w.address cur.store) := by
  simp only [Foreign.effect,Program.step,Foreign.offer,site,progressed]
  cases f.exec w.address cur.store <;> rfl

private theorem related (p : Pair h c) (stack : Parents hs cs) (flow : Flow p.plan h.address x y) :
    Joint (progressed h hs x) (progressed c cs y) := by
  cases flow with
  | missing => exact .pure .undefined
  | next ready => exact .pure (.active p ready stack)

private theorem missing (no : w.fetch cur.label = none) : Foreign.effect xs w cur ps = .pure .undefined := by
  simp [Foreign.effect,Foreign.offer,Program.step,no]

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
      apply Macro.twice
      change Joint _ (Foreign.effect ys c ⟨head,cur.store⟩ cs)
      change c.fetch (Exit.mk head cur.store).label = some _ at jump_
      rw [transfer_ jump_,address p]
      exact related p stack finish

variable {host : Foreign.Host σ} {a b : BlockEffect}

theorem forward (same : Joint a b) (fired : Foreign.Step host a s next final) :
    ∃ out, Foreign.Step host b s out final ∧ Related next out := by
  cases fired with
  | pure eq =>
    cases eq; cases same
    rename_i after_
    exact ⟨_,.pure rfl,after_⟩
  | query eq response =>
    cases eq; cases same
    rename_i q name args after_
    rw [name,args] at response
    exact ⟨_,.query rfl response,after_ _⟩

theorem backward (same : Joint a b) (fired : Foreign.Step host b s next final) :
    ∃ out, Foreign.Step host a s out final ∧ Related out next := by
  cases fired with
  | pure eq =>
    cases eq; cases same
    rename_i after_
    exact ⟨_,.pure rfl,after_⟩
  | query eq response =>
    cases eq; cases same
    rename_i q name args after_
    rw [←name,←args] at response
    exact ⟨_,.query rfl response,after_ _⟩

end ViveProofs.Renderer.Peeling
