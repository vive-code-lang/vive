-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Window

/-! A word-to-octet conversion succeeds exactly on 0..255.
    Widening returns the represented octet as an unsigned word. -/
namespace Vive.Core.Reference.Library.Collection

namespace Octet
open Adapter (Formula)
variable {c : Contract} {b : Branch c} {f : Frame}
def wide (x : Scalar) := compute .lowByte x 0

/-- Reading an unsigned octet's bits gives its value as a word. -/
private theorem bits_eq_wide (x : UInt8) (y : UInt64) :
    (IntOp.mk .bits ⟨false,.u8⟩ .word).eval x.toUInt64 y = some x.toUInt64 := by
  change some (intWord ((IntRep.mk false .u64).decode (intWord ((IntRep.mk false .u8).decode x.toUInt64)))) = _
  rw [IntRep.encode_decode64]
  congr 1
  apply UInt64.toNat_inj.mp
  have h := x.toNat_lt
  simp [intWord,IntRep.decode,IntRep.lower,IntRep.bits,IR.WordWidth.bits,IntegerBounds.lower]
  omega

private def widen? (b : Branch c) (f : Frame) (m dst i : Nat) (op : ScalarInstr)
    (read : ∀ s x, liveAt s i = .ok (.octet x) → scalarResult s op = .ok (some (.word x.toUInt64))) :
    Option (Adapter.Effect (world b) (.scalar dst op) f m) :=
  match h : f.slot i with
  | some (.atom (.octet a)) =>
    some ⟨true,f.set! dst (.word (.ref (wide a))),m,fun x => by
      have got : liveAt ((world b x).slots f) i = .ok (.octet (evaluate x.val a).toUInt8) :=
        Adapter.Structured.live (symbols b x) h
      dsimp only
      rw [runOp,read _ _ got,Adapter.Env.put]
      rfl⟩
  | _ => none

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
  | .scalar d (.wordOfOctet i) => widen? b f m d i _ fun _ _ h => by
    rw [scalarResult,h]
    rfl
  | .scalar d (.integer ⟨.bits,⟨false,.u8⟩,target⟩ (.reg i) (.lit _)) =>
    if hit : target = .word then
      widen? b f m d i _ fun _ _ h => by
        simp only [hit,scalarResult,readInteger,h,bind,pure,Except.bind,Except.pure,bits_eq_wide,Option.map_some]
        rfl
    else none
  | .scalar d (.octetOfWord i) => do
    let ⟨v,h⟩ ← Adapter.Reader.number f i
    let a := Formula.get v
    let ⟨ok,small⟩ ← ask b (.cmp .lt a 256)
    return ⟨ok,out f a d ok,m,fun x => narrow x a (wordValue x h) (small x)⟩
  | _ => none
end Octet

end Vive.Core.Reference.Library.Collection
