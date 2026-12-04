-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Window

/-! A word-to-octet conversion succeeds exactly on 0..255.
    Widening returns the represented octet as an unsigned word. -/
namespace Vive.Core.Reference.Library.Collection

namespace Octet
open Adapter (Formula)
variable {c : Contract} {b : Branch c} {f : Frame}
def wide (x : Scalar) := compute .lowByte x 0

private theorem widen (x : Given b) (a : Scalar) (src : f.slot i = some (octet a)) :
    runOp pol ((world b x).slots f) m (.scalar dst (.wordOfOctet i)) =
      .ok ⟨true,(world b x).slots (f.set! dst (.word (.ref (wide a)))),m⟩ := by
  have got : liveAt ((world b x).slots f) i = .ok (.octet (evaluate x.val a).toUInt8) :=
    Adapter.Structured.live (symbols b x) src
  rw [runOp,scalarResult,got,Adapter.Env.put]
  rfl

private def out (f : Frame) (a : Scalar) (dst : Nat) (ok : Bool) :=
  if ok then f.set! dst ((octet a).symbol) else f
private theorem narrow (x : Given b) (a : Scalar) (v : readArg ((world b x).slots f) i = .ok (evaluate x.val a))
    (small : Question.test x.val (.cmp .lt a 256) = ok) :
    runOp pol ((world b x).slots f) m (.scalar dst (.octetOfWord i)) =
      .ok ⟨ok,(world b x).slots (out f a dst ok),m⟩ := by
  change decide ((evaluate x.val a).toNat < 256) = ok at small
  simp only [runOp,scalarResult,v,bind,Except.bind,pure,Except.pure]
  cases ok
  · rw [if_neg (of_decide_eq_false small)]; rfl
  · rw [if_pos (of_decide_eq_true small)]
    simp only [out,↓reduceIte,Adapter.Env.put]; rfl

def effect? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .scalar d (.wordOfOctet i) =>
    match h : f.slot i with
    | some (.atom (.octet a)) => some ⟨true,f.set! d (.word (.ref (wide a))),m,fun x => widen x a h⟩
    | _ => none
  | .scalar d (.octetOfWord i) => do
    let ⟨v,h⟩ ← Adapter.Reader.number f i
    let a := Formula.get v
    let ⟨ok,small⟩ ← ask b (.cmp .lt a 256)
    return ⟨ok,out f a d ok,m,fun x => narrow x a (wordValue x h) (small x)⟩
  | _ => none
end Octet

end Vive.Core.Reference.Library.Collection
