-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Mask.Shape
import Vive.Core.Reference.Library.Bytes.Lanes.Compare

/-! The four-pair shortcut checks alternating leads and
    continuations. Its no-underflow mask guarantees that every
    lead has a nonzero payload above its bottom bit. -/
namespace Vive.Core.Reference.Library.UTF8

namespace Pairs
open Bytes.Lanes (lane stream)
def groups : UInt64 := 0xe0c0e0c0e0c0e0c0
def pattern : UInt64 := 0xc080c080c080c080
def payload : UInt64 := 0x1e001e001e001e00
def one : UInt64 := 0x0100010001000100
def marker : UInt64 := 0x8000800080008000
def step (w : UInt64) := (w &&& payload)-one
def accepts (w : UInt64) := w &&& groups = pattern ∧ step w &&& marker = 0
instance (w : UInt64) : Decidable (accepts w) := inferInstanceAs (Decidable (_ ∧ _))
def odd (i : Nat) := i%2 = 1
instance (i) : Decidable (odd i) := inferInstanceAs (Decidable (_ = _))
private def fields (i : Nat) :=
  lane groups i = (if odd i then 224 else 192) ∧ lane pattern i = (if odd i then 192 else 128) ∧
  lane payload i = (if odd i then 30 else 0) ∧ lane one i = (if odd i then 1 else 0) ∧ lane marker i = (if odd i then 128 else 0)
private instance (i) : Decidable (fields i) := by unfold fields; infer_instance
private theorem constants (h : i<8) : fields i := (show ∀j : Fin 8, fields j.val by decide +kernel) ⟨i,h⟩

private def tests (a : UInt8) :=
  (a &&& 128 = 0 → a.toNat<128) ∧
  (a &&& 224 = 192 → a &&& 30 ≠ 0 → 194≤a.toNat ∧ a.toNat<224) ∧
  (a &&& 192 = 128 → continuation a.toNat)
private instance (x) : Decidable (tests x) := by unfold tests; infer_instance
set_option maxRecDepth 2048 in
private theorem each (a : UInt8) : tests a := Bytes.Lanes.byByte (P := tests) (by decide +kernel) a

private theorem narrow (h : accepts w) (lt : i<8) (yes : odd i) : (lane (step w) i).toNat < 128 := by
  have e := congrArg (fun x => lane x i) h.2
  dsimp only at e
  rw [Bytes.Lanes.band,(constants lt).2.2.2.2,if_pos yes,Bytes.Lanes.zeroAt] at e
  exact (each _).1 e

private theorem noCarry (h : accepts w) : Bytes.Lanes.NoCarry (lane (step w)) (lane one) 8 := by
  intro i lt
  rw [(constants lt).2.2.2.1]
  by_cases yes : odd i
  · rw [if_pos yes]
    have n := narrow h lt yes
    change _+1 < 256
    omega
  · rw [if_neg yes]
    exact (lane (step w) i).toNat_lt

private theorem enough (h : accepts w) (lt : i<8) (yes : odd i) : lane w i &&& 30 ≠ 0 := by
  have n := narrow h lt yes
  have e : step w+one=w &&& payload := UInt64.sub_add_cancel ..
  have f := congrArg (fun x => lane x i) e
  dsimp only at f
  rw [Bytes.Lanes.add (noCarry h) lt,Bytes.Lanes.band,(constants lt).2.2.2.1,(constants lt).2.2.1,if_pos yes,if_pos yes] at f
  intro z
  rw [z] at f
  have t := congrArg UInt8.toNat f
  rw [UInt8.toNat_add] at t
  change (_+1)%256=0 at t; omega

private theorem before (h : accepts w) (lt : i<8) (yes : odd i) :
    194 ≤ (lane w i).toNat ∧ (lane w i).toNat<224 := by
  have f := congrArg (fun x => lane x i) h.1
  dsimp only at f
  rw [Bytes.Lanes.band,(constants lt).1,(constants lt).2.1,if_pos yes,if_pos yes] at f
  exact (each _).2.1 f (enough h lt yes)
private theorem after (h : accepts w) (lt : i<8) (yes : ¬odd i) : continuation (lane w i).toNat := by
  have f := congrArg (fun x => lane x i) h.1
  dsimp only at f
  rw [Bytes.Lanes.band,(constants lt).1,(constants lt).2.1,if_neg yes,if_neg yes] at f
  exact (each _).2.2 f

private theorem scalar (h : accepts w) (lt : i+1<8) (even : ¬odd i) :
    Scalar (stream w (i+2)) (i+2) ∧ size (stream w (i+2))=2 := by
  obtain ⟨lo,hi⟩ := before h lt (show odd (i+1) by unfold odd at *; omega)
  have val := after h (i := i) (by omega) even
  let f := stream w (i+2)
  have a : 194 ≤ head f := lo
  have b : head f < 224 := hi
  have n : size f=2 := by simp [size,width,b,show ¬head f<128 by omega]
  have cont : first (head f) (f 1).toNat := by
    simp only [first,low,high,show head f≠224 by omega,show head f≠237 by omega,
      show head f≠240 by omega,show head f≠244 by omega,↓reduceIte]; exact val
  change Scalar f _ ∧ size f=2
  refine ⟨⟨.inr ⟨a,by omega⟩,by omega,?_⟩,n⟩
  intro j p q; have one : j=1 := by omega
  rw [one]; exact cont

private theorem run (h : accepts w) (len : n≤4) : Clean (stream w (n*2)) (n*2) := by
  induction n with
  | zero => exact .empty _
  | succ n ih =>
    rw [Nat.succ_mul]
    obtain ⟨l,sz⟩ := scalar h (i := n*2) (by omega) (by unfold odd; omega)
    refine .more l ?_
    rw [sz,Mask.next_stream,Nat.add_sub_cancel]; exact ih (by omega)

theorem correct (h : accepts w) : scan (Bytes.Lanes.bytes w) 8 = valid 8 := (run (n := 4) h (by decide)).valid
end Pairs

end Vive.Core.Reference.Library.UTF8
