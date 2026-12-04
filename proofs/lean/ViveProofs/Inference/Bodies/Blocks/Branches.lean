-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Pending
import ViveProofs.Inference.Bodies.Blocks.Nested

/-! The branch solver visits every arm from the enclosing
    lexical scope. It transfers control at the end of the
    statement exactly when all arms transfer. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

namespace Arms

private def handle (site : Site) (before : Set) (action : α → Solve Bool) (x : α) (prior : Option Set) :
    Solve (ForInStep (Option Set)) := do
  modify (reset before)
  unless ← nested (action x) do
    if let some old := prior then samePending site old
    return .yield (some (←get).pending)
  return .yield prior

private theorem handle_eq (site before) (action : α → Solve Bool) (x : α) (prior) :
    handle site before action x prior = (modify (reset before) >>= fun _ => nested (action x) >>= fun stop =>
      next site prior stop >>= fun b => pure (.yield b)) := by
  unfold handle
  apply congrArg (Bind.bind (modify (reset before)))
  funext _
  apply congrArg (Bind.bind (nested (action x)))
  funext b
  cases b <;> cases prior <;> simp [next,←bind_pure_comp,bind_assoc]

def visit (site : Site) (before : Set) (action : α → Solve Bool) : List α → Option Set → Solve Bool
  | [], prior => close prior
  | x::xs,prior => modify (reset before) >>= fun _ => nested (action x) >>= fun stop =>
      next site prior stop >>= visit site before action xs

private theorem walk (xs : List α) (site before action prior) :
    (forIn xs prior (handle site before action) >>= close) = visit site before action xs prior := by
  induction xs generalizing prior with
  | nil => simp [visit]
  | cons x xs ih => simp only [List.forIn_cons,handle_eq,bind_assoc,pure_bind,ih,visit]

theorem branches_eq (site : Site) (arms : Array α) (action : α → Solve Bool) :
    branches site arms action = (get >>= fun q => visit site q.pending action arms.toList none) := by
  unfold branches
  apply congrArg (Bind.bind get)
  funext q
  change (forIn arms none (handle site q.pending action) >>= close) = _
  rw [←Array.forIn_toList,walk]

def rule (read : α → Rule World Bool) : List α → Bool → Rule World Bool
  | [], stop => Rule.value fun _ => stop
  | x::xs, stop => thenFixed (read x) fun b => rule read xs (stop && b)

def Ready (allowed : Token → Prop) (c : Config) (action : α → Solve Bool) (spec : α → Rule World Bool) (xs : List α) :=
  ∀ x ∈ xs, ∀ q, Entry allowed q → config q = c → Tracks q (world q) (fixed (spec x)) (nested (action x))

private theorem used {m : Solve α} {f : α → Solve β} (eq : m q = .ok x q)
    (h : Tracks q ctx spec (f x)) : Tracks q ctx spec (m >>= f) := by
  have same : observe (m >>= f) q = observe (f x) q := by
    unfold observe
    simp only [Bind.bind,EStateM.bind,eq]
  unfold Tracks; rw [same]; exact h

theorem visit_spec {action : α → Solve Bool} {before : Set} (ok : Ready allowed c action spec xs) (ctx : Entry allowed q) (cfg : config q = c)
    (empty_ : Empty prior) (blank : before.isEmpty = true) :
    Tracks q (world q) (fixed (rule spec xs prior.isNone)) (visit site before action xs prior) := by
  induction xs generalizing q prior with
  | nil => exact close_spec ctx empty_
  | cons a xs ih =>
    apply reset_spec ctx before blank
    let current := ctx.after (restore ctx blank)
    have origin : config (reset before q) = c := cfg
    apply Tracks.follow current.context (ok a (.head _) _ current origin)
    intro b z _ next_
    have fresh_ := current.after next_
    obtain ⟨value,step_,clear,flag⟩ := next_spec (site := site) z fresh_.settled prior empty_ b
    rw [←flag]
    exact used step_ (ih (fun x h => ok x (.tail _ h)) fresh_ ((stable next_.same).trans origin) clear)

theorem branches_spec {action : α → Solve Bool} {xs : Array α} (ok : Ready allowed (config q) action spec xs.toList) (ctx : Entry allowed q) :
    Tracks q (world q) (fixed (rule spec xs.toList true)) (branches site xs action) := by
  rw [branches_eq]
  exact visit_spec ok ctx rfl empty_none ctx.settled

theorem map (f : α → β) (spec : β → Rule World Bool) (xs : List α) (stop : Bool) :
    rule (spec ∘ f) xs stop = rule spec (xs.map f) stop := by
  induction xs generalizing stop <;> simp [rule, *]

end Arms

end ViveProofs.Inference.Bodies.Blocks
