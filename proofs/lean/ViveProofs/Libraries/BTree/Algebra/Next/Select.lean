-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Next.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Next

open Relations.Merge (test)

def entry : Mode → Nat
  | .merge _ => 8
  | .probe _ => 12
  | .right => 16
  | .done => 19
  | .edge _ => 23
  | .skip false => 29
  | .skip true => 32
  | .drain => 33

theorem choose (t : Trees) (g : Layout p q pr) (c : State)
    (run_ : At p pol q 14 (entry c.mode) m (bank t c none s) P) :
    At p pol q 14 3 m (bank t c none s) P := by
  obtain ⟨tag,a,b⟩ := c
  cases tag
  case drain =>
    refine test (g.body.site 3) false rfl ?_
    refine test (g.body.site 28) false rfl ?_
    exact test (g.body.site 31) false rfl run_
  case skip last =>
    refine test (g.body.site 3) false (by cases last <;> rfl) ?_
    cases last
    · exact test (g.body.site 28) true rfl run_
    · refine test (g.body.site 28) false rfl ?_
      exact test (g.body.site 31) true rfl run_
  case' merge k => cases k
  case' probe hit => cases hit
  case' edge last => cases last
  all_goals refine test (g.body.site 3) true rfl ?_
  case merge.union => exact test (g.body.site 4) true rfl run_
  all_goals refine test (g.body.site 4) false rfl ?_
  case merge.intersection => exact test (g.body.site 5) true rfl run_
  all_goals refine test (g.body.site 5) false rfl ?_
  case merge.difference => exact test (g.body.site 6) true rfl run_
  all_goals refine test (g.body.site 6) false rfl ?_
  case merge.symmetric => exact test (g.body.site 7) true rfl run_
  all_goals refine test (g.body.site 7) false rfl ?_
  case probe.true => exact test (g.body.site 10) true rfl run_
  all_goals refine test (g.body.site 10) false rfl ?_
  case probe.false => exact test (g.body.site 11) true rfl run_
  all_goals refine test (g.body.site 11) false rfl ?_
  case right => exact test (g.body.site 15) true rfl run_
  all_goals refine test (g.body.site 15) false rfl ?_
  case done => exact test (g.body.site 18) true rfl run_
  all_goals refine test (g.body.site 18) false rfl ?_
  case edge.false => exact test (g.body.site 21) true rfl run_
  case edge.true =>
    refine test (g.body.site 21) false rfl ?_
    exact test (g.body.site 22) true rfl run_

end Next

end Algebra

end ViveProofs.Libraries.BTree
