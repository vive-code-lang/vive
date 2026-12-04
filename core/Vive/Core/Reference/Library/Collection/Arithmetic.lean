-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Window

/-! Word calculations including refusal on a zero divisor and both
    outputs of Euclidean division. -/
namespace Vive.Core.Reference.Library.Collection

namespace Arithmetic
open Adapter (Formula)
variable {c : Contract} {b : Branch c}

private def answer (q r : Nat) (f : Frame) (a d : Scalar) :=
  (f.set! q (.word (.ref (compute .quotient a d)))).set! r (.word (.ref (compute .remainder a d)))
private theorem divides (x : Given b) (f : Frame) (num : readArg ((world b x).slots f) m = .ok (evaluate x.val a))
    (den : readArg ((world b x).slots f) n = .ok (evaluate x.val d)) (zero : Question.test x.val (.cmp .eq d 0)=z) :
    runOp policy ((world b x).slots f) mem (.divmod q r m n)=
      .ok ⟨!z,(world b x).slots (if z then f else answer q r f a d),mem⟩ := by
  change (evaluate x.val d == 0)=z at zero
  simp only [runOp,num,den,zero,bind,Except.bind,pure,Except.pure]
  cases z
  · simp only [Bool.false_eq_true,↓reduceIte,answer,Adapter.Env.put]; rfl
  · rfl

private def zero? (b : Branch c) (d : Scalar) : Option (Fact b (.cmp .eq d 0)) :=
  match d with
  | .lit n => some ⟨n == 0,fun _ => rfl⟩
  | v => ask b (.cmp .eq v 0)

def effect? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .divmod q r a d => do
    let ⟨i,h⟩ ← Adapter.Reader.number f a
    let ⟨j,k⟩ ← Adapter.Reader.number f d
    let den := Formula.get j
    let ⟨z,eq⟩ ← zero? b den
    return ⟨!z,if z then f else answer q r f (Formula.get i) den,m,fun x =>
      divides x f (wordValue x h) (wordValue x k) (eq x)⟩
  | .countZeros side j a => do
    let ⟨i,h⟩ ← Adapter.Reader.number f a
    return ⟨true,f.set! j (.word (.ref (.zeros side (Formula.get i)))),m,fun x => by
      dsimp only; rw [runOp,wordValue x h,Adapter.Env.put]; rfl⟩
  | _ => none
end Arithmetic

end Vive.Core.Reference.Library.Collection
