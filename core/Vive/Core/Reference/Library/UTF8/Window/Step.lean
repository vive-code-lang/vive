-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Check

/-! The inner loop chooses a scalar or a leading ASCII run. Each successful step carries a proof
    that the consumed bytes form whole scalars. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter
def asciiCount := (Formula.zeros .high (data &&& .lit Bytes.Lanes.high)) >>> 3
def body : Tree Move := .branch (lt used stop)
  (.branch (lt leading (imm 128)) (.leaf (.skip asciiCount)) (.branch (lt leading (imm 194)) (malformed 1)
    (.branch (lt (imm 244) leading) (malformed 1) restricted))) (.leaf .done)

private theorem count (x : Current) : (val x asciiCount).toNat = ASCII.size x.w :=
  Endian.shifting (n := 3) (by decide) (Vive.BitEnd.high.count (Mask.highs x.w))

theorem step (x : Current) : Sound x (read x body) := by
  have balance := x.sum
  simp only [body,branch,lt_,used_,stop_,header,nat x (n:=128) (by decide),
    nat x (n:=194) (by decide),nat x (n:=244) (by decide),leaf]
  split
  · have pos : 0<x.left := by omega
    split
    · simp only [Sound,count]; exact ASCII.skip (w := x.w) (by assumption)
    split
    · exact refused x pos (by unfold lead; omega)
    split
    · exact refused x pos (by unfold lead; omega)
    · exact restricted_ x pos (by omega) (by omega)
  · change x.left=0
    omega

end Vive.Core.Reference.Library.UTF8.Window
