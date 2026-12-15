-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ContentKey.Operations
import Vive.Core.Reference.Library.ProductKey.Integer.Fold
import Vive.Core.Reference.Library.WordVector.Comparison

namespace Vive.Core.Reference.Library.ProductKey
open Machine

structure Scalar where
  n : UInt64
  deriving DecidableEq, Inhabited

instance : ContentKey Scalar where
  stored x := .word x.n
  units _ := 0
  contents x := [x.n]
  fold x s := Digest.update s x.n
  agree h _ := by rw [(List.cons.inj h).1]

instance : ContentKey.Operations Scalar where
  digest? folding _ q := do
    let c ← body? q (Digest.code (Digest.kind folding) IntDomain.word.rep true) 1
    return ⟨⟨Digest.fuel true folding,0⟩,fun x s => Digest.computed c.down (.word (w:=x.n)) s⟩
  equal? p q := do
    let c ← body? q WordVector.Comparison.equal.code 2
    return ⟨⟨4,0⟩,fun {pol m} x y => by
      have check := WordVector.Comparison.equal.compares (p:=p) (pol:=pol) (m:=m) c.down x.n y.n 1
      change Returns _ _ 4 _ _ true (WordVector.Comparison.args _ _ (if decide ([x.n]=[y.n]) then 1 else 0)) _
      simp only [decide_eq_true_eq,List.cons.injEq,and_true]
      simpa [WordVector.Comparison.answer] using check⟩

end Vive.Core.Reference.Library.ProductKey
