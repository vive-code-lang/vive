-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Scheduled.Probe
import Vive.Core.Reference.Library.Dialogue.Method
import Vive.Core.Reference.Library.Dialogue.Reader

/-! A projected dialogue consumes actual invocation trees and their
    local journals. A dispatch can refuse or interleave the two
    children before the parent continues. -/
namespace Vive.Core.Reference.Library.Dialogue.Scheduled

open Interleaving.CallTree (Eval Observe Quiet)
open Interleaving.Hosted (Driver)
open Vive.Memory (Interleave)
variable {o : Observe α} {d : Driver σ} {e : Env}

inductive Route where
  | done (tag : Bool) (slots : Cells)
  | branch (test : Condition) (yes no : Route)
  | call (target : Target) (args : Cells) (layout : Replies) (yes no : Route)
  | dispatch (l r : Target) (left right : Cells) (yes no : Route)
  deriving DecidableEq

def Route.of : Script → Route
  | .done b s => .done b s
  | .branch test l r => .branch test (.of l) (.of r)
  | .call f s t l r => .call f s t (.of l) (.of r)

abbrev Post (α : Type) := List α → Bool → Slots → Prop
abbrev Answers (α : Type) := Target → Slots → Post α

def calls (o : Observe α) (d : Driver σ) (p : Checked) (policy : RunPolicy) : Answers α :=
  fun dst args log ok out => match dst with
  | .procedure name => ∃ q, Machine.findProc p name = .ok q ∧ Eval o d p policy (Machine.frame q args) log ok out
  | _ => False

theorem call (f : Method p dst) (local_ : f.proc.decl.nativeLeaf = none) :
    calls o d p policy dst args log ok out ↔ Eval o d p policy (Machine.frame f.proc args) log ok out := by
  rcases f with ⟨name,proc,found,rfl⟩
  change proc.decl.nativeLeaf = none at local_
  simp [target,local_,calls,found]

def prior (post : Post α) (xs : List α) : Post α := fun ys => post (xs ++ ys)

/-- A reply rule is checked only at the carried inputs of the selected
    path. A returning child on this dispatch profile retains its
    argument cells, including queue, pool, token and worker count. -/
def Needs (reply : Answers α) : Route → Env → Post α → Prop
  | .done b s, e, post => post [] b (e.slots s)
  | .branch c y n, e, post => if c.holds e then Needs reply y e post else Needs reply n e post
  | .call f s layout y n, e, post =>
    ∀ xs ok out, reply f (e.slots s) xs ok out →
      (layout.on ok).holds (e.slots s) out ∧
      (if ok then Needs reply y (e.bind out e.mem) (prior post xs) else Needs reply n (e.bind out e.mem) (prior post xs))
  | .dispatch l r left right y n, e, post =>
    Needs reply n e post ∧
    ∀ a b v w xs ys log, reply l (e.slots left) xs a v → reply r (e.slots right) ys b w → Interleave xs ys log →
      a = true ∧ b = true ∧ Prefix (e.slots left) v ∧ Prefix (e.slots right) w ∧ Needs reply y e (prior post log)

abbrev Ending (α : Type) := {σ : Type} → Driver σ → RunPolicy → Bool → Slots → Post α

def Then (end_ : Ending α) (post : Post α) (d : Driver σ) (policy : RunPolicy) : Post α := fun log ok out =>
  ∃ xs ys tag vals, log = xs ++ ys ∧ post xs tag vals ∧ end_ d policy tag vals ys ok out

theorem Then.prior {end_ : Ending α} (r : Then end_ (prior post xs) d policy log b out) :
    Then end_ post d policy (xs ++ log) b out := by
  obtain ⟨pre,after,_,_,rfl,h,t⟩ := r
  exact ⟨xs ++ pre,after,_,_,(List.append_assoc ..).symm,h,t⟩

structure Plan (o : Observe α) (p : Checked) (start : Env → Machine.Frame) (end_ : Ending α) where
  route : Route
  follows : ∀ {σ : Type} {d : Driver σ} {e : Env} {post log tag out},
    Needs (calls o d p e.policy) route e post → Eval o d p e.policy (start e) log tag out →
      Then end_ post d e.policy log tag out

theorem Needs.branch {c : Condition} (h : Needs reply (.branch c y n) e post) :
    Needs reply (if c.holds e then y else n) e post := by
  unfold Needs at h
  split <;> rename_i b <;> simpa [b] using h

end Vive.Core.Reference.Library.Dialogue.Scheduled
