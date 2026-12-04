-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Binding
import ViveProofs.Inference.Bodies.Blocks.Returns
import ViveProofs.Inference.Bodies.Blocks.Traversal
import ViveProofs.Inference.Bodies.Blocks.Assign
import ViveProofs.Inference.Bodies.Blocks.Branch
import ViveProofs.Inference.Bodies.Blocks.Count
import ViveProofs.Inference.Bodies.Blocks.Transfer
import ViveProofs.Inference.Bodies.Blocks.While

/-! The source proof composes across each lexical state
    transition and ends at exactly the production block result. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Verified (allowed : Token → Prop) (env : TypeEnv) (s : Stmt) :=
  ∀ q lead, Entry allowed q → q.env = env → Tracks q (world q) (step (config q) s) (action s lead)

private theorem scan_each {xs : List Stmt} (every : ∀ s ∈ xs, Verified allowed env s)
    (start : Entry allowed q) (match_ : q.env = env) (lead stop : Bool) :
    Tracks q (world q) (resume (config q) xs stop) (scan xs lead stop) := by
  induction xs generalizing q lead stop with
  | nil => rw [empty,scan]; exact Tracks.pure start.context stop
  | cons s xs ih =>
    cases stop
    · rw [continue_]
      change Tracks q _ (block (config q) (s :: xs)) _
      rw [cons]
      refine Tracks.sequence start.context.captures (every s (.head _) _ _ start match_) ?_
      intro v z cs h
      rw [←stable h.same]
      exact ih (fun a mem => every a (.tail _ mem)) (start.after h) (h.same.env.trans match_) _ v
    · obtain ⟨_,err⟩ := unreachable_ (s := s) (lead := lead) xs q
      exact failed err (by simp [resume,Rule.guarded])

theorem block_of_each (start : Entry allowed q) (xs : Array Stmt)
    (every : ∀ s ∈ xs, Verified allowed q.env s) :
    Tracks q (world q) (block (config q) xs.toList) (statements xs top) := by
  rw [body]
  exact scan_each (xs := xs.toList) (by simpa using every) start rfl top false

private theorem arms (every : ∀ st ∈ xs, Verified allowed env st) : Checked allowed env xs :=
  fun _ start eq => block_of_each start xs (eq.symm ▸ every)

theorem Form.verifies (shape : Form allowed env s) : Verified allowed env s := by
  induction shape with
  | ret value => exact fun _ _ ctx _ => returns value ctx
  | binding value note => exact fun _ _ ctx eq => binds value ctx.context (eq.symm ▸ note)
  | assignment no value => exact fun _ _ ctx e => Assign.statement value ctx.context (e.symm ▸ no)
  | branch test _ _ y n => exact fun _ _ ctx e => chooses ctx test (e.symm ▸ arms y) (e.symm ▸ arms n)
  | loop test _ body => exact fun _ _ ctx e => loops ctx test (e.symm ▸ arms body)
  | count test _ body => exact fun _ _ ctx e => counts ctx test (e.symm ▸ arms body)
  | transfer => exact fun _ _ ctx _ => transfers ctx

def Forms (allowed : Token → Prop) (env : TypeEnv) (xs : Array Stmt) := ∀ s ∈ xs, Form allowed env s

theorem generates (forms : Forms allowed q.env xs) (ctx : Entry allowed q) :
    Tracks q (world q) (block (config q) xs.toList) (statements xs top) :=
  block_of_each ctx xs (fun s mem => (forms s mem).verifies)

theorem block_iff (forms : Forms allowed q.env xs) (ctx : Entry allowed q) (init : FreshBody q) :
    Returns (closeResult (statements xs top) q) terminal_ ↔
      PrincipalType (Alternatives q (world q)) (forget (block (config q) xs.toList)) q.env terminal_ :=
  (generates forms ctx).forget.close_result init

end ViveProofs.Inference.Bodies.Blocks

