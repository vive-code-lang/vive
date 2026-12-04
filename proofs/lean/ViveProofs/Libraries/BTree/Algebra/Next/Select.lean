-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Next.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Next

open Relations.Merge (test)

def entry : Mode → Nat
  | .merge _ => 2
  | .probe true => 4
  | .right => 7
  | .probe false => 10
  | .done => 27
  | .edge false => 14
  | .edge true => 16
  | .skip false => 18
  | .skip true => 22
  | .drain => 23

theorem choose (t : Trees) (g : Layout p q pr) (c : State)
    (run_ : PC p q pol m t c (entry c.mode) s) : PC p q pol m t c 1 s := by
  obtain ⟨tag,a,b⟩ := c
  cases tag with
  | merge k => exact test (g.body.site 1) true (by cases k <;> rfl) run_
  | probe yes =>
    refine test (g.body.site 1) false (by cases yes <;> rfl) ?_
    cases yes
    · refine test (g.body.site 3) false rfl ?_
      refine test (g.body.site 6) false rfl ?_
      refine test (g.body.site 9) true rfl ?_
      exact run_
    · refine test (g.body.site 3) true rfl ?_
      exact run_
  | right =>
    refine test (g.body.site 1) false rfl ?_
    refine test (g.body.site 3) false rfl ?_
    refine test (g.body.site 6) true rfl ?_
    exact run_
  | done =>
    refine test (g.body.site 1) false rfl ?_
    refine test (g.body.site 3) false rfl ?_
    refine test (g.body.site 6) false rfl ?_
    refine test (g.body.site 9) false rfl ?_
    refine test (g.body.site 12) true rfl ?_
    exact run_
  | edge yes =>
    refine test (g.body.site 1) false (by cases yes <;> rfl) ?_
    cases yes
    · refine test (g.body.site 3) false rfl ?_
      refine test (g.body.site 6) false rfl ?_
      refine test (g.body.site 9) false rfl ?_
      refine test (g.body.site 12) false rfl ?_
      refine test (g.body.site 13) true rfl ?_
      exact run_
    · refine test (g.body.site 3) false rfl ?_
      refine test (g.body.site 6) false rfl ?_
      refine test (g.body.site 9) false rfl ?_
      refine test (g.body.site 12) false rfl ?_
      refine test (g.body.site 13) false rfl ?_
      refine test (g.body.site 15) true rfl ?_
      exact run_
  | skip yes =>
    refine test (g.body.site 1) false (by cases yes <;> rfl) ?_
    cases yes
    · refine test (g.body.site 3) false rfl ?_
      refine test (g.body.site 6) false rfl ?_
      refine test (g.body.site 9) false rfl ?_
      refine test (g.body.site 12) false rfl ?_
      refine test (g.body.site 13) false rfl ?_
      refine test (g.body.site 15) false rfl ?_
      refine test (g.body.site 17) true rfl ?_
      exact run_
    · refine test (g.body.site 3) false rfl ?_
      refine test (g.body.site 6) false rfl ?_
      refine test (g.body.site 9) false rfl ?_
      refine test (g.body.site 12) false rfl ?_
      refine test (g.body.site 13) false rfl ?_
      refine test (g.body.site 15) false rfl ?_
      refine test (g.body.site 17) false rfl ?_
      refine test (g.body.site 21) true rfl ?_
      exact run_
  | drain =>
    refine test (g.body.site 1) false rfl ?_
    refine test (g.body.site 3) false rfl ?_
    refine test (g.body.site 6) false rfl ?_
    refine test (g.body.site 9) false rfl ?_
    refine test (g.body.site 12) false rfl ?_
    refine test (g.body.site 13) false rfl ?_
    refine test (g.body.site 15) false rfl ?_
    refine test (g.body.site 17) false rfl ?_
    refine test (g.body.site 21) false rfl ?_
    exact run_


end Next

end Algebra

end ViveProofs.Libraries.BTree
