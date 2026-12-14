-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Last

namespace Vive.Core.Reference.Library.PackedKey.BytesMatch
open Machine
variable {p : Checked} {q : CheckedProc} (x : Input) (k : Stroke)
private def area (x : Input) (k : Stroke) : Suffix.Area x.r :=
  ⟨.compare,#[none,word x.k.size,word x.r.len.toUInt64,word x.r.group.toUInt64,word x.r.len.toUInt64,
    word x.r.rem.toUInt64,k.prev,word x.r.group.toUInt64,k.value,k.offset,k.read,none,some (ContentKey.view x.k)]⟩

variable (c : Body q code 39)
include c

private theorem read (fits : x.fits) (agrees : x.agrees x.r.group) :
    goal p x 34 ⟨q,22,row x x.r.group k (last x)⟩ := by
  let f := row x x.r.group k (last x)
  have test : runOp x.r.policy f x.r.mem (.cmp .eq (.reg 14) (.lit 0))=
      .ok ⟨x.r.rem.toUInt64==0,f,x.r.mem⟩ := rfl
  have next : Returns p x.r.policy 33 ⟨q,if x.r.rem.toUInt64==0 then 60 else 23,f⟩
      x.r.mem true (out x) x.r.mem := by
    by_cases h : x.r.rem=0
    · rw [h]
      have width : x.r.width=x.r.group := by rw [x.r.split,if_pos h];rfl
      have e := x.hit fits (width.symm ▸ agrees)
      exact Returns.extend (result x k (last x) x.r.group e (c.site 60) (c.site 61)) (by omega)
    · rw [beq_eq_false_iff_ne.mpr (x.r.nonzero h)]
      have width : x.r.width=x.r.group+1 := by rw [x.r.split,if_neg h]
      have follow (z : Suffix.State) : Suffix.Runs p x.r q (area x k) 8 29 (word (x.r.packet x.r.group)) z (out x) :=
        readLast x k z c width fits agrees
      exact Suffix.reads (area x k) (bound c) h follow
  exact next.before (step (c.site 22) test)

theorem tail (fits : x.fits) (agrees : x.agrees x.r.group) :
    goal p x 36 ⟨q,20,row x x.r.group k⟩ := by
  let low := row x x.r.group k
  let mid := row x x.r.group k {length:=word x.r.len.toUInt64}
  let high := row x x.r.group k (last x)
  have len : runOp x.r.policy low x.r.mem (.len 15 1)=.ok ⟨true,mid,x.r.mem⟩ := rfl
  have mask : runOp x.r.policy mid x.r.mem (.bin .band 14 (.reg 15) (.lit 7))=.ok ⟨true,high,x.r.mem⟩ := by
    unfold high last Query.rem
    rw [←Extent.tailSize _ x.r.sized];rfl
  exact Returns.before (read (p:=p) x k c fits agrees) ((step (c.site 20) len).trans (step (c.site 21) mask))

end Vive.Core.Reference.Library.PackedKey.BytesMatch
