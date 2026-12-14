-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorSplice.Open.Code

/-! The selected drain receives either the original interval or all of
    the exchanged donor. The private mode records which vector to return. -/
namespace Vive.Core.Reference.Library.VectorSplice.Open
open Machine
open Collection.Dense
variable (h : Certificate p q) (x : Input)

include h in
theorem staged (ok : x.valid) :
    Returns p x.policy (44+6*x.dst.len) ⟨q,13,both x x.allocation.cap g⟩ x.allocation.mem true
      (x.out x.allocation.cap x.staged) x.allocation.mem := by
  let m := x.allocation.mem
  let a := both x x.allocation.cap g
  let b := local_ x (owned {x.dst with cap:=x.allocation.cap}) (owned x.src) g none none (word x.first)
  let c := local_ x (owned {x.dst with cap:=x.allocation.cap}) (owned x.src) g none (word x.stop) (word x.first)
  let d := local_ x none (owned x.src) g none (word x.stop) (word x.first)
    (drain:=some (VectorDrain.drain x.allocation.cap x.staged.removed))
  let e := d.set! 12 (word 1)
  let t := (local_ x none none g none (word x.stop)).set! 4 (some (x.staged.wrap x.allocation.cap))
  have first : runOp x.policy a m (.set 11 (.reg 1)) = .ok ⟨true,b,m⟩ := rfl
  have end_ : runOp x.policy b m (.set 10 (.reg 2)) = .ok ⟨true,c,m⟩ := rfl
  have mark : runOp x.policy d m (.set 12 (.lit 1)) = .ok ⟨true,e,m⟩ := rfl
  have keep : runOp x.policy e m (.pack 4 [15,3,11,12]) = .ok ⟨true,t,m⟩ := rfl
  have return_ : Returns p x.policy 3 ⟨q,16,d⟩ m true (x.out x.allocation.cap x.staged) m :=
    ⟨t,(step (h.body.site 16) mark).trans ((step (h.body.site 17) keep).trans (ret (h.body.site 18))),rfl⟩
  have ran := h.drain.cert.executes x.region
  simp only [Adapter.Call.runs,VectorDrain.begin_,if_pos (show x.region.valid from ok),
    decide_eq_true (show x.region.valid from ok)] at ran
  have worker := h.drain.call (s:=c) (h.body.site 15) rfl ran (Nat.le_refl 4) rfl return_
  exact ((worker.before (step (h.body.site 14) end_)).before (step (h.body.site 13) first)).extend (by
    change 38+6*(x.dst.len-x.first.toNat)+1+3+1+1 ≤ _
    omega)

include h in
private theorem entire (ok : x.valid) :
    Returns p x.policy (38+6*x.width)
      (frame h.drain.proc #[owned ⟨x.src.cap,x.removed.toArray⟩,word 0,word x.width.toUInt64,none])
      x.allocation.mem true
      #[none,word 0,word x.width.toUInt64,some (VectorDrain.drain x.src.cap x.installed.removed)] x.allocation.mem := by
  have len := (x.lengths ok).2.1
  have fit : x.removed.length < UInt64.size := len ▸ width_fits x
  let r : Rearrange.Input := ⟨x.src.cap,x.removed,fit,0,x.width.toUInt64,x.allocation.mem,x.policy⟩
  have full : r.stop.toNat=r.xs.length := (UInt64.toNat_ofNat_of_lt' (width_fits x)).trans len.symm
  have valid : r.valid := ⟨Nat.zero_le _,Nat.le_of_eq full⟩
  have cursor : VectorDrain.cursor r=x.installed.removed := by
    simp only [VectorDrain.cursor,VectorDrain.outside,VectorDrain.selected,Rearrange.between,
      full,show r.first.toNat=0 by rfl,List.take_zero,List.drop_zero,Nat.sub_zero,List.take_length,List.drop_length]
    rfl
  have ran := h.drain.cert.executes r
  simp only [Adapter.Call.runs,VectorDrain.begin_,if_pos valid,decide_eq_true valid,cursor,r,
    UInt64.toNat_zero,Nat.sub_zero,len] at ran
  exact ran

include h in
theorem installed (ok : x.valid) :
    Returns p x.policy (43+6*x.width) ⟨q,32,sealed x g x.wanted.items.toList x.removed n⟩
      x.allocation.mem true (x.out x.src.cap x.installed) x.allocation.mem := by
  let m := x.allocation.mem
  let a := sealed x g x.wanted.items.toList x.removed n
  let b := sealed x g x.wanted.items.toList x.removed n (word 0)
  let c := local_ x (owned x.wanted) none g (word x.stop) n (word 0)
    (drain:=some (VectorDrain.drain x.src.cap x.installed.removed))
  let d := c.set! 12 (word 0)
  let t := (local_ x none none g (word x.stop) n).set! 4 (some (x.installed.wrap x.src.cap))
  have cut : runOp x.policy a m (.set 11 (.lit 0)) = .ok ⟨true,b,m⟩ := rfl
  have mark : runOp x.policy c m (.set 12 (.lit 0)) = .ok ⟨true,d,m⟩ := rfl
  have keep : runOp x.policy d m (.pack 4 [15,0,11,12]) = .ok ⟨true,t,m⟩ := rfl
  have return_ : Returns p x.policy 3 ⟨q,34,c⟩ m true (x.out x.src.cap x.installed) m :=
    ⟨t,(step (h.body.site 34) mark).trans ((step (h.body.site 35) keep).trans (ret (h.body.site 36))),rfl⟩
  have worker := h.drain.call (s:=b) (h.body.site 33) rfl (entire h x ok) (Nat.le_refl 4) rfl return_
  exact (worker.before (step (h.body.site 32) cut)).extend (by omega)

end Vive.Core.Reference.Library.VectorSplice.Open
