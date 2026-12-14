-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.From.Allocate

namespace Vive.Core.Reference.Library.PackedKey.From
open Machine

private theorem opens (x : Input) :
    runOp x.r.policy (start x) x.r.mem (.openWindow ⟨4,0,.reg 1,.reg 2,none⟩)=
      .ok ⟨decide x.valid,if x.valid then start x (Bytes.view x.window) else start x,x.r.mem⟩ := by
  have view : readByteView (start x) 0=.ok x.r.view := rfl
  have first : readArg (start x) (.reg 1)=.ok x.offset := rfl
  have count : readArg (start x) (.reg 2)=.ok x.count := rfl
  simp only [runOp,view,count,readWindowStart,first,bind,Except.bind,pure,Except.pure,
    Option.bind,ByteCopy.Window.window]
  unfold Input.valid UTF8.Request.len
  by_cases h : x.offset.toNat+x.count.toNat≤x.r.view.length
  · simp only [if_pos h,decide_eq_true h];rfl
  · simp only [if_neg h,decide_eq_false h]

private theorem creates (w : Worker p (Adapter.Implementation Zero.spec p)) (c : Body q (code w.name) 37)
    (x : Input) : (spec x).runs p q (w.cert.cost.fixed+42+7*(spec x).units) := by
  have blank : x.args none ++ Array.replicate 37 none=start x := by
    apply Array.toList_inj.mp
    rw [Array.toList_append,Array.toList_replicate];rfl
  have first := opens x
  unfold spec
  by_cases h : x.valid
  · rw [dif_pos h]
    rw [decide_eq_true h,if_pos h] at first
    change Returns p x.r.policy (w.cert.cost.fixed+42+7*(x.count.toNat/8)) (frame q (x.args none))
      x.r.mem x.request.allowed (output x h) x.memory
    rw [frame,entry_vacant_locals c.vacant,blank]
    exact ((allocate w c x h).before (step (c.site 0) first)).extend (by omega)
  · rw [dif_neg h]
    rw [decide_eq_false h,if_neg h] at first
    change Returns p x.r.policy (w.cert.cost.fixed+42+7*(x.count.toNat/8)) (frame q (x.args none))
      x.r.mem false (x.args none) x.r.mem
    rw [frame,entry_vacant_locals c.vacant,blank]
    have no : Returns p x.r.policy 2 ⟨q,0,start x⟩ x.r.mem false (x.args none) x.r.mem :=
      ⟨_,(step (c.site 0) first).trans (ret (c.site 53)),rfl⟩
    exact no.extend (by omega)

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let w ← Worker.find? p q 1 (Zero.certify? p)
  let c ← body? q (code w.name) 37
  return ⟨⟨w.cert.cost.fixed+42,7⟩,creates w c.down⟩

end Vive.Core.Reference.Library.PackedKey.From
