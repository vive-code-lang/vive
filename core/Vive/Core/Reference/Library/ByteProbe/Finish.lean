-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteProbe.Model

namespace Vive.Core.Reference.Library.ByteProbe
open Machine
variable {K : Type} [WordMap.KeyForm K] {E : CheckedProc → Type}
variable {m : Mode} (x : Input K) (c : Certificate K E m p q) (h inc : Option Value)
include c

theorem found (y : WordMap.Pair K) (resident : x.answer=some y) :
    x.finishes m p 3 ⟨q,m.pc 5,x.row m x.search.cursor y h inc none (word 1)⟩ := by
  let f := x.row m x.search.cursor y h inc none (word 1)
  have cmp : runOp x.r.policy f x.r.mem (.cmp .eq (.reg 11) (.lit 0))=.ok ⟨false,f,x.r.mem⟩ := by cases m <;>rfl
  unfold Input.finishes
  rw [resident]
  have next : Returns p x.r.policy 2 ⟨q,m.found,f⟩ x.r.mem true (x.result m x.search.cursor (some y)) x.r.mem := by
    cases m with
    | borrow =>
      have yes : Returns p x.r.policy 1 ⟨q,10,f⟩ x.r.mem true (x.result .borrow x.search.cursor (some y)) x.r.mem :=
        ⟨f,ret (c.body.site 10),rfl⟩
      exact yes.extend (by decide)
    | position =>
      let g := (f.set! 5 none).set! 8 none
      have end_ : runOp x.r.policy f x.r.mem (.endLoans [5,8])=.ok ⟨true,g,x.r.mem⟩ := rfl
      exact ⟨g,(step (c.body.site 23) end_).trans (ret (c.body.site 11)),rfl⟩
  exact next.before (step (c.site 5) cmp)

theorem vacant (empty : x.answer=none) :
    x.finishes m p 2 ⟨q,m.absent,x.row m x.search.cursor none h inc⟩ := by
  let f := x.row m x.search.cursor none h inc
  unfold Input.finishes
  rw [empty]
  cases m with
  | borrow =>
    let g := f.set! 6 (word 1)
    have miss : runOp x.r.policy f x.r.mem (.set 6 (.lit 1))=.ok ⟨true,g,x.r.mem⟩ := rfl
    exact ⟨g,(step (c.body.site 16) miss).trans (ret (c.body.site 17)),rfl⟩
  | position =>
    let g := f.set! 5 none
    have end_ : runOp x.r.policy f x.r.mem (.endLoans [5])=.ok ⟨true,g,x.r.mem⟩ := rfl
    exact ⟨g,(step (c.body.site 24) end_).trans (ret (c.body.site 17)),rfl⟩

end Vive.Core.Reference.Library.ByteProbe
