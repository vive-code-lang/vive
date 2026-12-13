-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Code

/-! The initialized prefix is always a whole number of rows.
    Each successful round appends the shorter of that prefix and
    the space left in the vector. -/
namespace Vive.Core.Reference.Library.Collection.Cloning.Repeat
open Request
open BufferRepeat (copied grown rounds)
variable {r : Request} {p : Checked} {q : CheckedProc} (b : Shape q)
local notation "op" => runOp r.policy
local notation "go" => run p r.policy q

private theorem append (more : k < r.times)
    (dest : liveAt slots 2 = .ok (r.prefixValue k)) (source : liveAt slots 0 = .ok (Store.slice r.data)) :
    op slots m (.appendSlice 2 0) = .ok ⟨true,slots.set! 2 (some (r.prefixValue (k+1))),m⟩ := by
  have room : (r.rows k).toArray.size + r.data.size ≤ r.total := by
    simp only [List.size_toArray,rows_length]
    change r.width*k + r.width ≤ r.width*r.times
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ more
  rw [appendSlice_at dest source,Store.unpack,if_pos room,material,prefixValue,rows_next,List.append_toArray]

include b
private theorem round (fit : r.fits_) (wide : 0 < r.width) (small : k < r.times) :
    let n := r.total.toUInt64
    let used := r.width*k
    go m (fuel+6) 18 (r.active k a d) = go m fuel 18
      (r.active (grown r.times k) (word (BufferRepeat.width n used)) (word (BufferRepeat.room n used))) := by
  let n := r.total.toUInt64
  let used := r.width*k
  let delta := BufferRepeat.width n used
  let rem := BufferRepeat.room n used
  let j := grown r.times k
  have size : n.toNat = r.total := UInt64.toNat_ofNat_of_lt' fit
  have lt : used < n.toNat := size.symm ▸ Nat.mul_lt_mul_of_pos_left small wide
  let s := r.active k a d
  let t := s.set! 9 (word rem)
  let u := t.set! 8 (word delta)
  let v := u.set! 2 (some (r.prefixValue j))
  have cmp : op s m (.cmp .lt (.reg 7) (.reg 4)) = .ok ⟨true,s,m⟩ := by
    rw [show true = decide (used.toUInt64 < n) by simp [UInt64.lt_iff_toNat_lt,BufferRepeat.cast (Nat.le_of_lt lt),lt]]; rfl
  have sub : op s m (.bin .sub 9 (.reg 4) (.reg 7)) = .ok ⟨true,t,m⟩ := rfl
  have lim : op t m (.select .lt 8 (.reg 9) (.reg 7) (.reg 9) (.reg 7)) = .ok ⟨true,u,m⟩ := by
    have x : readArg t (.reg 9) = .ok rem := rfl
    have y : readArg t (.reg 7) = .ok used.toUInt64 := rfl
    by_cases h : rem < used.toUInt64 <;>
      simp [runOp,x,y,IR.Cmp.eval,u,delta,BufferRepeat.width,←show rem=BufferRepeat.room n used from rfl,h,bind,Except.bind,pure,Except.pure]
  have pour : op u m (.extendWithin 2 (.lit 0) (.reg 8)) = .ok ⟨true,v,m⟩ := by
    have buf : readBuffer u 2 = .ok (r.total,(r.rows k).toArray) := rfl
    have last : readArg u (.reg 8) = .ok delta := rfl
    have width : delta.toNat = copied r.total used := by rw [show delta=BufferRepeat.width n used from rfl, BufferRepeat.width_eq (Nat.le_of_lt lt),size]
    simp only [runOp,buf,last,show readArg u (.lit 0) = .ok 0 from rfl,UInt64.toNat_zero,width,used,again r (Nat.le_of_lt small),
      bind,Except.bind,pure,Except.pure]
    rfl
  have updated : op v m (.len 7 2) = .ok ⟨true,r.active j (word delta) (word rem),m⟩ := by
    have len : readLength v 2 = .ok (r.rows j).toArray.size := rfl
    simp only [runOp,len,List.size_toArray,rows_length,bind,Except.bind,pure,Except.pure]; rfl
  exact (step (b.site 18) cmp).trans ((step (b.site 19) sub).trans ((step (b.site 20) lim).trans
    ((step (b.site 21) pour).trans ((step (b.site 22) updated).trans (jump (b.site 23))))))

theorem loop (fit : r.fits_) (wide : 0 < r.width) (pos : 0 < k) (le : k ≤ r.times) :
    Returns p r.policy (2+6*rounds r.times k) ⟨q,18,r.active k a d⟩ m true (r.args (some r.vector)) m := by
  by_cases more : k < r.times
  · have growth := BufferRepeat.advance pos more
    rw [rounds,dif_pos ⟨pos,more⟩,Nat.mul_succ,←Nat.add_assoc]
    exact (loop fit wide (Nat.lt_trans pos growth.1) growth.2).before (round b fit wide more)
  · have eq : k = r.times := by omega
    subst k
    let s := r.active r.times a d
    have cmp : op s m (.cmp .lt (.reg 7) (.reg 4)) = .ok ⟨false,s,m⟩ := by
      rw [show false = decide (r.total.toUInt64 < r.total.toUInt64) by simp]; rfl
    rw [rounds,dif_neg (by omega)]
    exact ⟨s,(step (b.site 18) cmp).trans (ret (b.site 24)),rfl⟩
termination_by r.times-k
decreasing_by omega

theorem multiple (fit : r.fits_) (nonempty : r.total ≠ 0) :
    Returns p r.policy (4+6*rounds r.times 1) ⟨q,16,r.start⟩ m true (r.args (some r.vector)) m := by
  have wide : 0 < r.width := Nat.pos_of_ne_zero (fun h=>nonempty (by simp [total,h]))
  have count : 0 < r.times := Nat.pos_of_ne_zero (fun h=>nonempty (by simp [total,h]))
  let first := r.start.set! 2 (some (r.prefixValue 1))
  have seed : op r.start m (.appendSlice 2 0) = .ok ⟨true,first,m⟩ := append count rfl rfl
  have used : op first m (.set 7 (.reg 3)) = .ok ⟨true,r.active 1 none none,m⟩ := by
    unfold active;rw [Nat.mul_one];rfl
  have rest := loop (p:=p) (m:=m) (a:=none) (d:=none) b fit wide (show 0 < 1 by decide) count
  exact ((rest.before (step (b.site 17) used)).before (step (b.site 16) seed)).extend (by omega)

theorem single (one : r.width = 1) (le : k ≤ r.times) :
    Returns p r.policy (4*(r.times-k)+4) ⟨q,11,r.small k prev⟩ m true (r.args (some r.vector)) m := by
  let mark := word k.toUInt64
  let s := r.small k mark
  have len : op (r.small k prev) m (.len 6 2) = .ok ⟨true,s,m⟩ := by
    have read : readLength (r.small k prev) 2 = .ok (r.rows k).toArray.size := rfl
    simp only [runOp,read,List.size_toArray,rows_length,one,Nat.one_mul,bind,Except.bind,pure,Except.pure]
    rfl
  have cmp : op s m (.cmp .lt (.reg 6) (.reg 4)) = .ok ⟨decide (k < r.times),s,m⟩ := by
    have eq : decide (k.toUInt64 < r.total.toUInt64) = decide (k < r.times) := by
      simp [UInt64.lt_iff_toNat_lt,total,one,BufferRepeat.cast le]
    rw [←eq]
    rfl
  by_cases h : k < r.times
  · rw [decide_eq_true h] at cmp
    have add : op s m (.appendSlice 2 0) = .ok ⟨true,r.small (k+1) mark,m⟩ := append h rfl rfl
    have rest := single (m:=m) (prev:=mark) (k:=k+1) one h
    exact ((((rest.before (jump (b.site 14))).before (step (b.site 13) add)).before
      (step (b.site 12) cmp)).before (step (b.site 11) len)).extend (by omega)
  · rw [decide_eq_false h] at cmp
    have done : Returns p r.policy 1 ⟨q,24,s⟩ m true (r.args (some r.vector)) m := by
      have e : k = r.times := by omega
      subst k
      exact ⟨_,ret (b.site 24),rfl⟩
    exact (((done.before (jump (b.site 15))).before (step (b.site 12) cmp)).before (step (b.site 11) len)).extend (by omega)
termination_by r.times-k
decreasing_by omega

end Vive.Core.Reference.Library.Collection.Cloning.Repeat
