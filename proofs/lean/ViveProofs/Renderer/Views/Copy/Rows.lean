-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Copy.Passage
import ViveProofs.Renderer.Views.Counted.State
import ViveProofs.Renderer.Words.LowBits

/-! Evaluate the comparison, scalar assignments and element transfer
    on the private frame. The narrowing mask preserves a loaded byte. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy
open Counted (operand constant)
open Workers (WordVal)
variable {find : C.Views.Program.Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List C.Views.Program.Saved}
variable (c : Check find w p) (a : Inputs w s j) (t : Locals) {m : Heap}

variable {get : C.Scalar.Lookup}

private theorem constant_word (k : UInt64) : WordVal get (constant k) k := eval_literal (word_range k)

private theorem mask (x : UInt8) : x.toUInt64 &&& 255 = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,show (255 : UInt64).toNat = 2^8-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  simp

private theorem narrowed {x : UInt8} (v : WordVal get (operand e) x.toUInt64) :
    C.Views.value get (octet e) = some x.toUInt64 := by
  have h : Eval get (octet e) .u32 x.toUInt64.toNat := by
    have val := Words.LowBits.mask v (constant_word 255) (.inr (by decide))
    rw [mask x] at val
    exact val
  rw [C.Views.value,h]
  change some ((C.Scalar.CType.u64.convert (x.toUInt64.toNat : Int)).toNat.toUInt64) = some x.toUInt64
  rw [Workers.word_cast]
  simp

include a in
theorem decideNext : Steps c s ks 1 0 t m (if t.read.toNat < j.count.toNat then 1 else 13) t m := by
  have v := condition ((asWord (reading c.layout a t)).lt (asWord (limit c.layout a t)))
  unfold access at v
  apply movement c (by decide) (by decide)
  simp [Route.row,Block.eval,v,UInt64.lt_iff_toNat_lt,c.path.2.1]
  split <;> rfl

include a in
theorem clear : Steps c s ks 1 1 t m 2 {t with sample := atom 0} m :=
  assign c (by decide) (by decide) rfl (integer (constant_word 0)) (writeSample c.layout.sample a.room t 0)

include a in
theorem readByte (rb : j.input.load? m t.read = some x) :
    Steps c s ks 1 2 t m 3 {t with element := atom x.toUInt64} m := by
  have r := integer (reading c.layout a t)
  unfold access at r
  have put : putWord w.vars (board w s t) c.route.scratch.element x.toUInt64 =
      some (board w s {t with element := atom x.toUInt64}) := writeElement c.layout.element a.room t _
  apply movement c (by decide) (by decide)
  simp [Route.row,Block.eval,C.Views.access,enabled,r,input c.layout a t,rb,put]

include a in
theorem retain (choice : i = 3 ∨ i = 8) (seen : t.element = atom x) : Steps c s ks 1 i t m (i+1) t m := by
  have spec : c.route.row p i = .assign c.route.scratch.element (operand c.route.scratch.element) (c.route.label (i+1)) := by
    rcases choice with rfl | rfl <;> rfl
  apply assign c (by omega) (by omega) spec (integer (loaded c.layout a t seen))
  simpa [board,←seen] using writeElement c.layout.element a.room t x

include a in
theorem captureElement (seen : t.element = atom x) :
    Steps c s ks 1 4 t m 5 {t with sample := atom x} m :=
  assign c (by decide) (by decide) rfl (integer (loaded c.layout a t seen)) (writeSample c.layout.sample a.room t x)

include a in
theorem advanceRead : Steps c s ks 1 5 t m 6 {t with read := t.read+1} m :=
  assign c (by decide) (by decide) rfl (integer (CountedLoop.increased (reading c.layout a t))) (writeRd c.layout.read a.room t _)

theorem resume : Steps c s ks 1 7 t m 8 t m := movement c (by decide) (by decide) rfl

include a in
theorem narrow {b : UInt8} (seen : t.element = atom b.toUInt64) : Steps c s ks 1 9 t m 10 t m := by
  apply assign c (by decide) (by decide) rfl (narrowed (loaded c.layout a t seen))
  simpa [board,←seen] using writeElement c.layout.element a.room t b.toUInt64

include a in
theorem writeByte {b : UInt8} (wb : j.output.store? m t.written b = some out) (seen : t.element = atom b.toUInt64) :
    Steps c s ks 1 10 t m 11 t out := by
  have x := integer (writing c.layout a t)
  have y := integer (loaded c.layout a t seen)
  unfold access at x y
  apply movement c (by decide) (by decide)
  simp [Route.row,Block.eval,C.Views.access,enabled,x,y,output c.layout a t,wb]

include a in
theorem advanceWritten : Steps c s ks 1 11 t m 12 {t with written := t.written+1} m :=
  assign c (by decide) (by decide) rfl (integer (CountedLoop.increased (writing c.layout a t))) (writeWr c.layout.written a.room t _)

theorem backedge : Steps c s ks 1 12 t m 0 t m := by
  apply movement c (by decide) (by decide)
  simp [Route.row,Block.eval,c.path.1]

end ViveProofs.Renderer.Views.ByteCopy
