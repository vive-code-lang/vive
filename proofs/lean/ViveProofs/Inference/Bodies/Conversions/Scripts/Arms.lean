-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Combine

/-! Arms share the generated solver. Each arm retains
    the parent environment and contributes its own list
    of hints, including at a terminal transfer. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


open Blocks.Arms (Set visit reset restore Empty next_spec)

def visits (read_ : α → Policy World Bool) : List α → Bool → Policy World Bool
  | [], stop => plain (Rule.value fun _ => stop)
  | x::xs, stop => join (read_ x) fun b => visits read_ xs (stop && b)

def CheckedArms (lang : Heads) (c : Config) (act : α → Solve Bool) (law : α → Policy World Bool) (xs : List α) :=
  ∀ x ∈ xs, ∀ q, Entry lang q → config q = c → Tracks q (world q) (retains (law x)) (nested (act x))

private theorem used {m : Solve α} {f : α → Solve β} (eq : m q = .ok x q)
    (h : Tracks q ctx law (f x)) : Tracks q ctx law (m >>= f) := by
  have same : observe (m >>= f) q = observe (f x) q := by
    unfold observe
    simp only [Bind.bind,EStateM.bind,eq]
  unfold Tracks; rw [same]; exact h

theorem visit_spec {act : α → Solve Bool} {before : Set} (ok : CheckedArms lang c act law xs)
    (ctx : Entry lang q) (cfg : config q = c) (empty_ : Empty prior) (blank : before.isEmpty = true) :
    Tracks q (world q) (retains (visits law xs prior.isNone)) (visit site before act xs prior) := by
  induction xs generalizing q prior with
  | nil =>
    apply (Tracks.lift (Blocks.Arms.close_spec ctx.plain empty_)).congr
    simp [visits,plain,retains,Blocks.fixed,and_assoc,and_comm,and_left_comm]
  | cons a xs ih =>
    have step_ := restore ctx.plain blank
    let current := ctx.after (erased step_)
    have origin : config (reset before q) = c := cfg
    apply Describes.enter (z := reset before q) _ step_ (fun _ m => m)
    change Tracks (reset before q) (world (reset before q)) (retains (visits law (a::xs) prior.isNone))
      (nested (act a) >>= fun stop => Blocks.Arms.next site prior stop >>= visit site before act xs)
    apply Tracks.join current.context (ok a (.head _) _ current origin)
    intro b z _ h
    have fresh_ := current.after h
    obtain ⟨_,pass,clear,flag⟩ := next_spec (site := site) z fresh_.settled prior empty_ b
    rw [←flag]
    exact used pass (ih (fun x h => ok x (.tail _ h)) fresh_ ((stable h).trans origin) clear)

theorem branches_spec {act : α → Solve Bool} {xs : Array α}
    (ok : CheckedArms lang (config q) act law xs.toList) (ctx : Entry lang q) :
    Tracks q (world q) (retains (visits law xs.toList true)) (branches site xs act) := by
  rw [Blocks.Arms.branches_eq]
  exact visit_spec ok ctx rfl Blocks.Arms.empty_none ctx.settled

theorem visits_map (f : α → β) (law : β → Policy World Bool) (xs : List α) (stop : Bool) :
    visits (law ∘ f) xs stop = visits law (xs.map f) stop := by
  induction xs generalizing stop <;> simp [visits, *]

end ViveProofs.Inference.Bodies.Conversions.Scripts
