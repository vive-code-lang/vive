-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ContentKey.Operations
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

private def scalar : List Instr :=
  [.step (.scalar 2 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.bin .xor 1 (.reg 1) (.reg 2)) 2 2,
   .step (.bin .mul 1 (.reg 1) (.lit 1099511628211)) 3 3,.ret true]

private def arg (x s : UInt64) := #[some (.reference (.word x) : Value),word s]

private theorem append_ (c : Body q scalar 1) (x s : UInt64) :
    Returns p pol 4 (frame q (arg x s)) m true (arg x (Digest.update s x)) m := by
  let row (a : UInt64) := arg x a ++ #[word x]
  rw [frame,entry_vacant_locals c.vacant]
  refine ⟨row (Digest.update s x),?_,rfl⟩
  calc
    _ = run p pol q m 3 1 (row s) := step (ok:=true) (c.site 0) rfl
    _ = run p pol q m 2 2 (row (s ^^^ x)) := step (ok:=true) (c.site 1) rfl
    _ = run p pol q m 1 3 (row (Digest.update s x)) := step (ok:=true) (c.site 2) rfl
    _ = _ := ret (c.site 3)


instance : ContentKey.Operations Scalar where
  fold? _ q := do
    let c ← body? q scalar 1
    return ⟨⟨4,0⟩,fun x s => append_ c.down x.n s⟩
  equal? p q := do
    let c ← body? q WordVector.Comparison.equal.code 2
    return ⟨⟨4,0⟩,fun {pol m} x y => by
      have check := WordVector.Comparison.equal.compares (p:=p) (pol:=pol) (m:=m) c.down x.n y.n 1
      change Returns _ _ 4 _ _ true (WordVector.Comparison.args _ _ (if decide ([x.n]=[y.n]) then 1 else 0)) _
      simp only [decide_eq_true_eq,List.cons.injEq,and_true]
      simpa [WordVector.Comparison.answer] using check⟩

end Vive.Core.Reference.Library.ProductKey
