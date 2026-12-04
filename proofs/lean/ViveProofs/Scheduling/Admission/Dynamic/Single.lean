-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Commute
import ViveProofs.Concurrency.Interference.Calls
import Vive.Compiler.Correspondence.Scheduling.Routing

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Interference (bodies eachGate Member Independent)

private def silent (q : CheckedProc) :=
  (List.range q.code.size).all (fun i => !request ⟨q,i,#[]⟩)

private def excluded (p : Checked) (name : String) := (bodies p name).toOption.any (·.all silent)

/-- In each dispatch at most one arm can issue conditional
    launches. This is a call graph property, so it allows
    unbounded iteration and recursion in the parent. -/
def single (p : Checked) := eachGate p fun site => excluded p site.left.name || excluded p site.right.name

private theorem no_vote (quiet : excluded p name) (entry_ : Machine.findProc p name = .ok q)
    (tree : Hosted.Visits src p names policy q args t) (seen : a ∈ leaves (job t)) :
    request a.frame = false := by
  cases reach : bodies p name <;> simp only [excluded,reach,Except.toOption,Option.any] at quiet
  · contradiction
  have init : Member p name q := ⟨name,.root List.mem_cons_self,entry_⟩
  have here := (Member.leaves tree init a seen).included reach
  have passive := List.all_eq_true.mp quiet _ here
  have inside := ((Interference.known tree).2 a seen).2
  have no := List.all_eq_true.mp passive _ (List.mem_range.mpr inside)
  change (!request a.frame) = true at no
  simpa using no

/-- The ordinary interference proof lifts to successive
    decisions when two peers cannot share the decision cursor. -/
theorem independent (one : single p) (tree : Hosted.Visits src p names policy q args t)
    (base : Independent (Interference.advance p cfg policy) m (job t)) :
    Independent (action p cfg policy) (m,bits) (job t) := by
  induction tree with
  | active | done => trivial
  | joining live site lf rf l r il ir =>
    refine ⟨il base.1,ir base.2.1,?_⟩
    have valid := eachGate.lookup one live.site.known site
    intro a ha b hb
    apply commute (base.2.2 a ha b hb)
    rcases Bool.or_eq_true_iff.mp valid with L | R
    · exact .inl (no_vote L lf l ha)
    · exact .inr (no_vote R rf r hb)

end ViveProofs.Scheduling.Admission.Dynamic
