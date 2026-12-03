-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Facts

/-! A batch of initializers adds one recorded value at a time, in
    lexical order, before control transfers to the repeated body. -/
namespace Vive.C.Scalar.Motion

inductive Batch (keys : List Place) (a : Address) (dst : Need) : Need → List Action → Prop where
  | done (enough : n.covers dst) : Batch keys a dst n []
  | more (m : Memo) (appendable : CanAdd keys a n m) (rest : Batch keys a dst (n.add m) xs) :
      Batch keys a dst n (m.assign :: xs)

def Batch.check (keys : List Place) (a : Address) (dst n : Need) :
    (xs : List Action) → Option (PLift (Batch keys a dst n xs))
  | [] => if h : n.covers dst then some ⟨.done h⟩ else none
  | .assign (.outer key) e :: xs => do
    let m : Memo := ⟨key,e,(← Formula.read e).down⟩
    if h : CanAdd keys a n m then return ⟨.more m h (← check keys a dst (n.add m) xs).down⟩
    none
  | _ => none

end Vive.C.Scalar.Motion
