-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorSplice.Open.Route

namespace Vive.Core.Reference.Library.VectorSplice.Open
open Machine Collection Collection.Dense

def Certificate.cost (h : Certificate p q) : Adapter.Cost := ⟨94+h.reserve.cert.cost.bound 0,12⟩

private def quota (h : Certificate p q) (x : Input) := 87+h.reserve.cert.cost.bound 0+12*(x.dst.len+x.src.len)
private def result (x : Input) : Slots :=
  if x.allocation.ok then x.out x.session.cap x.session.value else x.args

variable (h : Certificate p q) (x : Input)

include h in
private theorem admitted (ok : x.valid) :
    Returns p x.policy (84+12*(x.dst.len+x.src.len))
      ⟨q,if x.allocation.ok then 10 else 37,both x x.allocation.cap g⟩
      x.allocation.mem x.allocation.ok (result x) x.allocation.mem := by
  cases granted : x.allocation.ok
  · have cap := (x.denied granted).1
    simp only [cap,result,granted,Bool.false_eq_true,↓reduceIte]
    have no : Returns p x.policy 1 ⟨q,37,both x x.dst.cap g⟩ x.allocation.mem false x.args x.allocation.mem :=
      ⟨_,ret (h.body.site 37),rfl⟩
    exact no.extend (by omega)
  · simp only [result,granted,↓reduceIte]
    exact selected h x ok granted

include h in
private theorem prepared (ok : x.valid) :
    Returns p x.policy (quota h x) ⟨q,7,both x x.dst.cap none⟩ x.mem
      x.allocation.ok (result x) x.allocation.mem := by
  let a := both x x.dst.cap none
  have cmp : runOp x.policy a x.mem (.cmp .le (.reg 7) (.reg 6)) =
      .ok ⟨decide (x.src.len≤x.width),a,x.mem⟩ := by
    rw [←cmp_le (sized x.source) (width_fits x)];rfl
  by_cases enough : x.src.len≤x.width
  · rw [decide_eq_true enough] at cmp
    have status : x.allocation=⟨true,x.dst.cap,x.mem⟩ := if_pos enough
    have tail_ := admitted (g:=none) h x ok
    simp only [status,↓reduceIte] at tail_ ⊢
    exact (tail_.before (step (h.body.site 7) cmp)).extend (by unfold quota;omega)
  rw [decide_eq_false enough] at cmp
  let g := word x.surplus.toUInt64
  let b := both x x.dst.cap g
  have extra : runOp x.policy a x.mem (.bin .sub 8 (.reg 7) (.reg 6)) = .ok ⟨true,b,x.mem⟩ := by
    conv => rhs;unfold b g Input.surplus;rw [←word_sub (by omega : x.width≤x.src.len)]
    rfl
  have alloc := h.reserve.cert.executes x.reserve
  have status : x.allocation=Capacity.result x.reserve Append.mode := if_neg enough
  have callee : Returns p x.policy (h.reserve.cert.cost.bound 0)
      (frame h.reserve.proc #[owned x.dst,g]) x.mem x.allocation.ok
      #[owned {x.dst with cap:=x.allocation.cap},g] x.allocation.mem := by
    rw [status];exact alloc
  have tail_ := admitted (g:=g) h x ok
  have call_ := h.reserve.call (s:=b) (h.body.site 9) rfl callee (Nat.le_refl 2) rfl tail_
  exact ((call_.before (step (h.body.site 8) extra)).before (step (h.body.site 7) cmp)).extend (by
    unfold quota;omega)

private def entry (x : Input) (first stop count width : Option Value := none) : Slots :=
  #[owned x.dst,word x.first,word x.stop,owned x.src,none,count,width,none,none,none,none,none,none,
    none,none,none,first,stop]

private def inspected (x : Input) (width : Option Value := none) :=
  entry x (word x.first) (word x.stop) (word x.dst.len.toUInt64) width

include h in
private theorem inspect :
    exec p x.policy (n+3) (frame q x.args) [] x.mem = run p x.policy q x.mem n 3 (inspected x) := by
  let a := entry x
  let b := entry x (word x.first)
  let c := entry x (word x.first) (word x.stop)
  have first : runOp x.policy a x.mem (.set 16 (.reg 1)) = .ok ⟨true,b,x.mem⟩ := rfl
  have stop : runOp x.policy b x.mem (.set 17 (.reg 2)) = .ok ⟨true,c,x.mem⟩ := rfl
  have size : runOp x.policy c x.mem (.len 5 0) = .ok ⟨true,inspected x,x.mem⟩ := rfl
  rw [Machine.frame,entry_vacant_locals h.body.vacant]
  exact (step (h.body.site 0) first).trans ((step (h.body.site 1) stop).trans (step (h.body.site 2) size))

include h in
private theorem measure (ordered : x.first.toNat ≤ x.stop.toNat) :
    run p x.policy q x.mem (n+2) 5 (inspected x) = run p x.policy q x.mem n 7 (both x x.dst.cap none) := by
  let b := inspected x (word x.width.toUInt64)
  have unwrap : x.width.toUInt64=x.stop-x.first := by
    unfold Input.width; rw [←word_sub ordered];simp
  have width : runOp x.policy (inspected x) x.mem (.bin .sub 6 (.reg 2) (.reg 1)) =
      .ok ⟨true,b,x.mem⟩ := by unfold b;rw [unwrap];rfl
  have size : runOp x.policy b x.mem (.len 7 3) = .ok ⟨true,both x x.dst.cap none,x.mem⟩ := rfl
  exact (step (h.body.site 5) width).trans (step (h.body.site 6) size)

include h in
private theorem bounded :
    Returns p x.policy (quota h x + 4) ⟨q,3,inspected x⟩ x.mem
      (begin_ x).ok (begin_ x).out (begin_ x).final := by
  let s := inspected x
  have lo : runOp x.policy s x.mem (.cmp .le (.reg 1) (.reg 2)) =
      .ok ⟨decide (x.first.toNat≤x.stop.toNat),s,x.mem⟩ := by
    rw [←cmp_le (UInt64.toNat_lt x.first) (UInt64.toNat_lt x.stop),
      show x.first.toNat.toUInt64=x.first by simp,show x.stop.toNat.toUInt64=x.stop by simp];rfl
  have hi : runOp x.policy s x.mem (.cmp .le (.reg 2) (.reg 5)) =
      .ok ⟨decide (x.stop.toNat≤x.dst.len),s,x.mem⟩ := by
    rw [←cmp_le (UInt64.toNat_lt x.stop) (sized x.dest),show x.stop.toNat.toUInt64=x.stop by simp];rfl
  have no : Returns p x.policy 1 ⟨q,37,s⟩ x.mem false x.args x.mem := ⟨s,ret (h.body.site 37),rfl⟩
  by_cases ordered : x.first.toNat≤x.stop.toNat
  · rw [decide_eq_true ordered] at lo
    by_cases inside : x.stop.toNat≤x.dst.len
    · rw [decide_eq_true inside] at hi
      have ok : x.valid := ⟨ordered,inside⟩
      simp only [begin_,if_pos ok,decide_eq_true ok,Bool.true_and]
      have ready := (prepared h x ok).before (measure h x ordered)
      exact (ready.before (step (h.body.site 4) hi)).before (step (h.body.site 3) lo)
    rw [decide_eq_false inside] at hi
    have invalid : ¬x.valid := fun ok => inside ok.2
    simp only [begin_,if_neg invalid,decide_eq_false invalid,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    exact ((no.before (step (h.body.site 4) hi)).before (step (h.body.site 3) lo)).extend (by omega)
  rw [decide_eq_false ordered] at lo
  have invalid : ¬x.valid := fun ok => ordered ok.1
  simp only [begin_,if_neg invalid,decide_eq_false invalid,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact (no.before (step (h.body.site 3) lo)).extend (by omega)

theorem Certificate.executes (h : Certificate p q) (x : Input) :
    (begin_ x).runs p q (h.cost.bound (x.dst.len+x.src.len)) :=
  ((bounded h x).before (inspect h x)).extend (by unfold quota cost Adapter.Cost.bound;dsimp;omega)

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation begin_ p q) := do
  let proof ← certify? p q
  return ⟨proof.cost,proof.executes⟩

end Vive.Core.Reference.Library.VectorSplice.Open
