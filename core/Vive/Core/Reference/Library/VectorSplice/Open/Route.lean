-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorSplice.Open.Exchange
import Vive.Core.Reference.Library.VectorSplice.Open.Stage

namespace Vive.Core.Reference.Library.VectorSplice.Open
open Machine
open Collection.Dense
variable (h : Certificate p q) (x : Input)

private theorem joined (ok : x.valid) (large : x.width ≤ x.src.len) :
    (base x).take x.stop.toNat ++ surplus x ++ (base x).drop x.stop.toNat = x.wanted.items.toList := by
  rw [base,←(spans x ok large).1,List.take_left,List.drop_left]
  change (x.leading ++ x.src.items.toList.take x.width) ++ x.src.items.toList.drop x.width ++ x.trailing =
    x.leading ++ x.src.items.toList ++ x.trailing
  rw [List.append_assoc x.leading,List.take_append_drop]

include h in
private theorem exchanged (ok : x.valid) (large : x.width ≤ x.src.len) (got : x.allocation.ok) :
    Returns p x.policy (81+12*(x.dst.len+x.src.len)) ⟨q,19,both x x.allocation.cap g⟩
      x.allocation.mem true (x.out x.src.cap x.installed) x.allocation.mem := by
  obtain ⟨_,len,extra⟩ := spans x ok large
  have fits : (base x).length+(surplus x).length < UInt64.size := by
    rw [len,extra]
    have ⟨room,cap⟩ := x.capacity got
    exact Nat.lt_of_le_of_lt (Nat.le_trans room cap) (by decide)
  let m := x.allocation.mem
  let cells := base x ++ surplus x
  let n := word (x.dst.len+x.surplus).toUInt64
  let a := sealed x g cells x.removed
  let b := sealed x g cells x.removed n
  have read : runOp x.policy a m (.len 10 0) = .ok ⟨true,b,m⟩ := by
    have size : cells.toArray.size=x.dst.len+x.surplus := by
      change (base x ++ surplus x).length = _
      rw [List.length_append,len,extra]
    conv => rhs;unfold b n;rw [←size]
    rfl
  have rank : x.stop.toNat ≤ (base x).length := by rw [len];exact ok.2
  have swap := Rotator.install (policy:=x.policy) (m:=m) h.rotate (base x) (surplus x)
    x.allocation.cap x.stop rank fits
  dsimp only at swap
  rw [joined x ok large,len,extra] at swap
  have done := installed (n:=n) (g:=g) h x ok
  have call_ := h.rotate.call (s:=b) (h.body.site 31) rfl swap (Nat.le_refl 4) rfl done
  have full := (call_.before (step (h.body.site 30) read)).before (transferred h x ok large got)
  exact full.extend (by unfold Input.surplus;omega)

private theorem cmp_eq (ha : a < UInt64.size) (hb : b < UInt64.size) :
    (a.toUInt64==b.toUInt64)=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' ha,UInt64.toNat_ofNat_of_lt' hb]

include h in
theorem selected (ok : x.valid) (got : x.allocation.ok) :
    Returns p x.policy (84+12*(x.dst.len+x.src.len)) ⟨q,10,both x x.allocation.cap g⟩
      x.allocation.mem true (x.out x.session.cap x.session.value) x.allocation.mem := by
  let f := both x x.allocation.cap g
  let m := x.allocation.mem
  have last : runOp x.policy f m (.cmp .eq (.reg 2) (.reg 5)) =
      .ok ⟨decide (x.stop.toNat=x.dst.len),f,m⟩ := by
    rw [←cmp_eq (UInt64.toNat_lt x.stop) (sized x.dest),show x.stop.toNat.toUInt64=x.stop by simp];rfl
  have empty : runOp x.policy f m (.cmp .eq (.reg 6) (.lit 0)) =
      .ok ⟨decide (x.width=0),f,m⟩ := by
    rw [←cmp_eq (width_fits x) (by decide : 0<UInt64.size)];rfl
  have short : runOp x.policy f m (.cmp .lt (.reg 7) (.reg 6)) =
      .ok ⟨decide (x.src.len<x.width),f,m⟩ := by
    rw [←cmp_lt (sized x.source) (width_fits x)];rfl
  have ordinary := staged (g:=g) h x ok
  by_cases suffix_ : x.stop.toNat=x.dst.len
  · rw [decide_eq_true suffix_] at last
    simp only [Input.session,if_pos (show x.deferred from Or.inl suffix_)]
    exact (ordinary.before (step (h.body.site 10) last)).extend (by omega)
  rw [decide_eq_false suffix_] at last
  by_cases insert : x.width=0
  · rw [decide_eq_true insert] at empty
    simp only [Input.session,if_pos (show x.deferred from Or.inr (Or.inl insert))]
    exact ((ordinary.before (step (h.body.site 11) empty)).before (step (h.body.site 10) last)).extend (by omega)
  rw [decide_eq_false insert] at empty
  by_cases small : x.src.len<x.width
  · rw [decide_eq_true small] at short
    simp only [Input.session,if_pos (show x.deferred from Or.inr (Or.inr small))]
    exact (((ordinary.before (step (h.body.site 12) short)).before
      (step (h.body.site 11) empty)).before (step (h.body.site 10) last)).extend (by omega)
  rw [decide_eq_false small] at short
  have route : ¬x.deferred := by simp [Input.deferred,suffix_,insert,small]
  simp only [Input.session,if_neg route]
  have go := exchanged (g:=g) h x ok (Nat.le_of_not_gt small) got
  exact (((go.before (step (h.body.site 12) short)).before
    (step (h.body.site 11) empty)).before (step (h.body.site 10) last)).extend (by omega)

end Vive.Core.Reference.Library.VectorSplice.Open
