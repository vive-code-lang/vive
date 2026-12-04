-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Visit

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open WordFacts.Feedback (Unique)
variable {net : Network g} {r : Round g fs}

abbrev cost (net : Network g) (name : String) := (proc net name).code.size

/-- Every recorded caller contains the physical call instruction. -/
def Charged (net : Network g) := ∀ n k : String, k ∈ net.graph.callers.getD n [] → cost net k ≠ 0

theorem charged (names : Unique g) : Charged (selected g root) := by
  intro n k found
  rcases (records g (Vive.Core.BitDemand.candidates g) root (.caller k n)).mp found with no | ⟨p,mem,ins,body,eq,direct⟩
  · contradiction
  · have source : (Vive.Core.BitDemand.candidates g).contains k := by
      rw [←eq]
      unfold Direct at direct
      split at direct
      · exact direct.2.1
      · contradiction
    obtain ⟨picked,named,_⟩ := worker names source
    have same : proc (selected g root) k = p := WordFacts.Feedback.identical names picked mem (named.trans eq.symm)
    intro zero
    change (proc (selected g root) k).code.size = 0 at zero
    rw [same] at zero
    simp [Array.eq_empty_of_size_eq_zero zero] at body

private theorem empty (zero : cost net n = 0) : (proc net n).graph.sites = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  unfold cost CheckedProc.code at zero
  rw [(proc net n).graph.frame_eq,Array.size_map] at zero
  exact zero

private theorem noCalls (zero : cost net n = 0) : (report net r n).calls = #[] := by
  rw [report,Worklist.observe_eq]
  unfold Worklist.report
  have eq := empty zero
  change (SSA.WordFacts.contextOf (net.workers.get! n) (fs n)).p.graph.sites = #[] at eq
  simp only [eq,Array.toList_empty,List.filterMap_nil]

private def free (net : Network g) (xs : List String) := xs.countP fun n => cost net n == 0

private theorem queuedCost (paid : Charged net) (zero : cost net n = 0) : ∀ k ∈ (update net r n).2, cost net k ≠ 0 := by
  unfold update
  rw [noCalls zero,←Array.foldl_toList,Array.toList_empty,List.foldl_nil]
  unfold incoming notify
  dsimp only
  split
  · exact paid n
  · simp

private theorem schedule (q : Queue) (xs : List String) (h : ∀ k ∈ xs, cost net k ≠ 0) :
    free net (xs.foldl Queue.push q).items = free net q.items := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (fun _ m => h _ (.tail _ m))]
    unfold Queue.push
    split
    · rfl
    · simp only [free,List.countP_cons,beq_iff_eq,h x (.head _),↓reduceIte,Nat.add_zero]

def rank (net : Network g) (r : Round g fs) := (r.budget,free net r.queue.items)

/-- Visiting a nonempty procedure spends its instruction count.
An empty procedure sends no exit demands and can wake only callers
with actual call instructions, so it removes one zero-cost visit. -/
theorem decreases (paid : Charged net) (head : r.queue.items = n :: tail) (ok : cost net n ≤ r.budget) :
    Prod.Lex (· < ·) (· < ·) (rank net (visit net r n tail)) (rank net r) := by
  unfold rank
  rw [visit_budget]
  by_cases zero : cost net n = 0
  · rw [show (proc net n).code.size = 0 from zero,Nat.sub_zero,visit_queue,schedule _ _ (queuedCost paid zero)]
    apply Prod.Lex.right
    simp only [free,pop,head,List.countP_cons,zero,beq_self_eq_true,↓reduceIte]
    omega
  · apply Prod.Lex.left
    change r.budget - cost net n < r.budget
    omega

end ViveProofs.Optimization.BitDemand.Calls
