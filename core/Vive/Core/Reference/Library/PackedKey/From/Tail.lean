-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.From.Last

namespace Vive.Core.Reference.Library.PackedKey.From
open Machine
private def area (x : Live) (k : Stroke) : Suffix.Area x.part :=
  let r := x.part
  ⟨.store,#[Bytes.view x.val.r.view,word x.val.offset,word x.val.count,none,
    none,word r.group.toUInt64,word r.len.toUInt64,word r.rem.toUInt64,k.prev,word r.group.toUInt64,k.pkt,k.start,
    x.carry r.group,word x.val.count]⟩

variable {p : Checked} {q : CheckedProc} (c : Body q (code name) 37) (x : Live) (k : Stroke)
include c

private theorem choose :
    goal p x 32 ⟨q,16,lastRow x k x.part.group (header x)⟩ := by
  let r := x.part
  let f := lastRow x k r.group (header x)
  have test : runOp r.policy f r.mem (.cmp .eq (.reg 13) (.lit 0))=
      .ok ⟨r.rem.toUInt64==0,f,r.mem⟩ := rfl
  have next : Returns p r.policy 31 ⟨q,if r.rem.toUInt64==0 then 57 else 17,f⟩ r.mem true x.out r.mem := by
    by_cases h : r.rem=0
    · rw [h]
      let a := {header x with closed:=true}
      have width : x.part.width=x.part.group := by rw [x.part.split,if_pos h];rfl
      have close : runOp r.policy f r.mem (.endLoans [4])=.ok ⟨true,lastRow x k x.part.width a,r.mem⟩ := by
        rw [width];rfl
      exact (Returns.before (pack (p:=p) c x k a) (step (c.site 57) close)).extend (by decide)
    · rw [beq_eq_false_iff_ne.mpr (r.nonzero h)]
      have width : x.part.width=x.part.group+1 := by rw [x.part.split,if_neg h]
      have follow (z : Suffix.State) : Suffix.Runs p r q (area x k) 6 29 (word (r.packet r.group)) z x.out :=
        store c x k z width
      exact Suffix.reads (area x k) (bound c) h follow
  exact next.before (step (c.site 16) test)

theorem tail : goal p x 34 ⟨q,14,row x x.part.group (x.carry x.part.group) k⟩ := by
  let r := x.part
  let low := lastRow x k r.group {}
  let mid := lastRow x k r.group {length:=word r.len.toUInt64}
  let high := lastRow x k r.group (header x)
  have len : runOp r.policy low r.mem (.len 14 4)=.ok ⟨true,mid,r.mem⟩ := rfl
  have mask : runOp r.policy mid r.mem (.bin .band 13 (.reg 14) (.lit 7))=.ok ⟨true,high,r.mem⟩ := by
    unfold high header Query.rem;rw [←Extent.tailSize _ r.sized];rfl
  exact Returns.before (choose (p:=p) c x k) ((step (c.site 14) len).trans (step (c.site 15) mask))

end Vive.Core.Reference.Library.PackedKey.From
