-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.States
import ViveProofs.Renderer.Peeling.Blocks

/-! Corresponding call sites either enter matching local frames
    or issue the same external request. Each possible reply resumes
    the pending transfer in a pair of related states. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
open Foreign (Query BlockEffect)
variable {h c : Worker} {cur : Exit} {site : Invocation}

inductive Joint : BlockEffect → BlockEffect → Prop where
  | pure (paired : Related s t) : Joint (.pure s) (.pure t)
  | query {q q' : Query} (name : q.symbol = q'.symbol) (args : q.arguments = q'.arguments)
      (after_ : ∀ reply, Related (q.resume reply) (q'.resume reply)) : Joint (.query q) (.query q')

inductive Macro (cs : List String) : BlockEffect → BlockEffect → Prop where
  | once (ok : Joint fast slow) : Macro cs fast slow
  | twice (ok : Joint fast (Foreign.effect cs worker current stack)) : Macro cs fast (.pure (.running worker current stack))

private theorem return_ (site : w.fetch cur.label = some (.ret flag)) :
    Foreign.effect xs w cur parents = .pure (Program.finish flag cur.store parents) := by
  cases parents <;> simp [Foreign.effect,Program.step,site,Program.finish]

private theorem internal (site_ : w.fetch cur.label = some (.call site)) (found : Worker.resolve xs site.symbol = some child) :
    Foreign.effect xs w cur parents = .pure (Program.enter xs site w cur.store parents) := by
  simp only [Foreign.effect,Program.step,site_,Foreign.offer,found]
  cases Program.enter xs site w cur.store parents <;> simp [guard,found] ; rfl

private def invoke (xs : List String) (w : Worker) (s : Invocation) (store : Store) (parents : List Program.Saved) : BlockEffect :=
  match Foreign.resolve xs s.symbol with
  | none => .pure .undefined
  | some f =>
    match s.enter f.params (fun _ => none) w.address store with
    | none => .pure .undefined
    | some ps =>
      match f.request ps with
      | none => .pure .undefined
      | some req => .query ⟨req.symbol,req.arguments,fun r => Foreign.commit w s store parents (req.release r) r.ok⟩

private theorem external (site_ : w.fetch cur.label = some (.call site)) (found : Worker.resolve xs site.symbol = none) :
    Foreign.effect xs w cur parents = invoke xs w site cur.store parents := by
  simp only [Foreign.effect,Program.step,Program.enter,site_,Foreign.offer,found,invoke]
  simp only [bind,Option.bind,found,guard,Option.isNone_none,↓reduceIte,pure]
  cases Foreign.resolve xs site.symbol with
  | none => rfl
  | some f =>
    simp only []
    cases site.enter f.params (fun _ => none) w.address cur.store with
    | none => rfl
    | some s => simp only []; cases f.request s <;> rfl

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
