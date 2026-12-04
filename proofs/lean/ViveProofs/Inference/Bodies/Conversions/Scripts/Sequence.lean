-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Resume
import ViveProofs.Inference.Bodies.Conversions.Scripts.Control
import ViveProofs.Inference.Bodies.Conversions.Scripts.While
import ViveProofs.Inference.Bodies.Conversions.Scripts.Count
import ViveProofs.Inference.Bodies.Conversions.Scripts.Binding
import ViveProofs.Inference.Bodies.Conversions.Scripts.Assignment
import ViveProofs.Inference.Bodies.Conversions.Returned

/-! The solver traverses statements in source order.
    Checking a block and closing its obligations
    implements the selected ground block judgment. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)

open Blocks (continue_ unreachable_ Forms)

abbrev Verified (lang : Heads) (env : TypeEnv) (s : Stmt) :=
  ∀ q lead, Entry lang q → q.env = env → Tracks q (world q) (step lang.target (config q) s) (action s lead)

private theorem scan_each {xs : List Stmt} (every : ∀ s ∈ xs, Verified lang env s)
    (start : Entry lang q) (match_ : q.env = env) (lead stop : Bool) :
    Tracks q (world q) (resume lang.target (config q) xs stop) (Blocks.scan xs lead stop) := by
  induction xs generalizing q lead stop with
  | nil => rw [empty,Blocks.scan]; exact Tracks.lift (Blocks.Tracks.pure start.context.base stop)
  | cons s xs ih =>
    cases stop
    · rw [continue_]
      change Tracks q _ (block lang.target (config q) (s :: xs)) _
      rw [cons]
      refine Tracks.sequence start.context.captures (every s (.head _) _ _ start match_) ?_
      intro v z cs h
      rw [←stable h]
      exact ih (fun a mem => every a (.tail _ mem)) (start.after h) (h.env.trans match_) _ v
    · obtain ⟨_,err⟩ := unreachable_ (s := s) (lead := lead) xs q
      exact failed err (by simp [resume,plain,Rule.guarded])

theorem block_of_each (start : Entry lang q) (xs : Array Stmt)
    (every : ∀ s ∈ xs, Verified lang q.env s) :
    Tracks q (world q) (block lang.target (config q) xs.toList) (statements xs top) := by
  rw [Blocks.body]
  exact scan_each (xs := xs.toList) (by simpa using every) start rfl top false

private theorem arms (every : ∀ st ∈ xs, Verified lang env st) : Checked lang env xs :=
  fun _ start eq => block_of_each start xs (eq.symm ▸ every)

theorem verifies (shape : Blocks.Form lang.allowed env s) : Verified lang env s := by
  induction shape with
  | ret value => exact fun _ _ ctx _ => returns (reads value) ctx
  | binding value note => exact fun _ _ ctx eq => binds (reads value) ctx.context (eq.symm ▸ note)
  | assignment no value => exact fun _ _ ctx e => writes (reads value) ctx.context (e.symm ▸ no)
  | branch test _ _ y n => exact fun _ _ ctx e => chooses ctx (reads test) (e.symm ▸ arms y) (e.symm ▸ arms n)
  | loop test _ body => exact fun _ _ ctx e => loops ctx (reads test) (e.symm ▸ arms body)
  | count test _ body => exact fun _ _ ctx e => counts ctx (reads test) (e.symm ▸ arms body)
  | transfer => exact fun _ _ ctx _ => transfers ctx


theorem generates (forms : Forms lang.allowed q.env xs) (ctx : Entry lang q) :
    Tracks q (world q) (block lang.target (config q) xs.toList) (statements xs top) :=
  block_of_each ctx xs (fun s mem => verifies (forms s mem))

theorem block_iff (forms : Forms lang.allowed q.env xs) (ctx : Entry lang q) (init : FreshBody q) :
    Returns (closeResult (statements xs top) q) terminal_ ↔
      Principal (Inference.Alternatives q (world q)) (forget (block lang.target (config q) xs.toList)) q.env terminal_ :=
  (generates forms ctx).forget.close_result init

end ViveProofs.Inference.Bodies.Conversions.Scripts
