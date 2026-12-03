-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Available

/-! The extra C check compares the live index and limit and the
    remaining capacity of each view. If successful, these tests
    establish the required index upper bounds for the copied body. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Bounded)
variable {p : Checked}

structure BoundedCheck (f : Member p texts) (d : Bounded) (i j : Nat) where
  spec : Bounded.Check
  proposed : Bounded.propose d.cond_ = some spec
  exact_ : d.cond_ = spec.test
  index : C.Views.word? f.worker.vars spec.idx = some i
  bound : C.Views.word? f.worker.vars spec.limit = some j
  distinct : d.edges.yes ≠ d.edges.no
  limit : Transfers.Retention p [(f.key.1,j)]
  views : ∀ v ∈ spec.views, Available f v

def boundedCheck? (f : Member p texts) (d : Bounded) (i j : Nat) : Option (BoundedCheck f d i j) :=
  match proposed : Bounded.propose d.cond_ with
  | none => none
  | some spec => do
    if h : d.cond_ = spec.test ∧ C.Views.word? f.worker.vars spec.idx = some i ∧
        C.Views.word? f.worker.vars spec.limit = some j ∧ d.edges.yes ≠ d.edges.no then
      let limit ← (Transfers.Retention.inspect p [(f.key.1,j)]).toOption
      let ok ← availableAll? f spec.views
      return ⟨spec,proposed,h.1,h.2.1,h.2.2.1,h.2.2.2,limit,ok.down⟩
    none

end Vive.Core.Native.ViewC.Group
