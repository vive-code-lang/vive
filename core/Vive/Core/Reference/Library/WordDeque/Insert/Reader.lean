-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Insert.Write

/-! Check the index before requesting growth, then select the shorter
    logical displacement and fill its final vacancy. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Insert
open Adapter

variable {q : Operation} {s : Label}
private theorem valid (x : Input α s) : IR.Cmp.le.eval x.val.a x.val.deq.len.toUInt64 = s.valid := by
  simpa using (cmp_le x.val.a.toNat_lt x.val.valid.length).trans x.input
private theorem full (q : Operation) (x : Input α s) : IR.Cmp.le.eval ((env q x).scalar (cap s)) x.val.deq.len.toUInt64 = s.full := by
  change IR.Cmp.le.eval ((values q x).scalar (cap s)) _ = _
  rw [capacity x]; exact (cmp_le x.val.valid.word x.val.valid.length).trans x.full
private theorem side (x : Input α s) :
    IR.Cmp.lt.eval (x.val.deq.len-x.val.a.toNat).toUInt64 x.val.a = s.right := by
  have fit := Nat.lt_of_le_of_lt (Nat.sub_le x.val.deq.len x.val.a.toNat) x.val.valid.length
  simpa using (cmp_lt fit x.val.a.toNat_lt).trans x.right
private theorem atZero (x : Input α s) : IR.Cmp.eq.eval (current x.val).head.toUInt64 0 = s.zero := by
  have ok : (current x.val).Valid := (Reserve.retained x.val.toRequest).valid
  exact (isZero (Nat.lt_of_le_of_lt ok.head_le ok.word)).trans x.zero
private theorem dist (x : Input α s) (ok : s.valid) : x.val.deq.len.toUInt64-x.val.a = (x.val.deq.len-x.val.a.toNat).toUInt64 := by
  simpa using word_sub (of_decide_eq_true (x.input.trans ok))
private theorem reverse (x : Input α s) (ok : s.ok q) : (current x.val).cap.toUInt64 - 1 = ((current x.val).cap-1).toUInt64 := by
  have h := spare x ok
  exact word_sub (show 1 ≤ (current x.val).cap by omega)
private theorem previous (x : Input α s) (ok : s.ok q) (z : s.zero = true) :
    (current x.val).cap.toUInt64-1 = (current x.val).prior.toUInt64 := by
  have h := spare x ok
  have yes : (current x.val).Valid := (Reserve.retained x.val.toRequest).valid
  rw [yes.prior (by omega),if_pos (of_decide_eq_true (x.zero.trans z))]
  exact reverse x ok
private theorem prior (x : Input α s) (ok : s.ok q) (nz : s.zero = false) :
    (current x.val).head.toUInt64-1 = (current x.val).prior.toUInt64 := by
  have h := spare x ok
  have yes : (current x.val).Valid := (Reserve.retained x.val.toRequest).valid
  have nz := of_decide_eq_false (x.zero.trans nz)
  rw [yes.prior (by omega),if_neg nz]
  exact word_sub (Nat.pos_of_ne_zero nz)

private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Label) : Reader (env (α:=α) q (s := s)) p where
  worker := worker p q s
  primitive op f m := write q s op f m <|> (metrics q s).effect? op f m <|> structured? (values q) op f m
  compare op a b := match op,a,b with
    | .le,.ref .a,.ref .len => some ⟨s.valid,valid⟩
    | .le,.ref k,.ref .len => if h : k = cap s then some ⟨s.full,fun x => by subst k; exact full q x⟩ else none
    | .lt,.ref .remaining,.ref .a => some ⟨s.right,side⟩
    | .eq,.ref .head,.lit n => if h : n = 0 then some ⟨s.zero,fun x => by subst n; exact atZero x⟩ else none
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .sub,.ref .len,.ref .a => if h : s.valid then some ⟨.ref .remaining,fun x => dist x h⟩ else none
    | .add,.ref .head,.ref .len => some ⟨.ref .sum,fun _ => (UInt64.ofNat_add ..).symm⟩
    | .sub,.ref .cap,.lit n =>
      if h : n = 1 ∧ s.ok q then
        if z : s.zero ∧ s.side q = .front then
          some ⟨.ref .prior,fun x => by obtain ⟨rfl,ok⟩ := h; exact previous x ok z.1⟩
        else some ⟨.ref .reverse,fun x => by obtain ⟨rfl,ok⟩ := h; exact reverse x ok⟩
      else none
    | .sub,.ref .head,.lit n =>
      if h : n = 1 ∧ s.ok q ∧ s.zero = false then
        some ⟨.ref .prior,fun x => by obtain ⟨rfl,ok,nz⟩ := h; exact prior x ok nz⟩ else none
    | _,_,_ => none

private def both (f : Bool → List Label) := f false ++ f true
def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) : Cases (q.spec (α:=α)) Label Mark (Payload Mark State) p where
  all := both fun a => both fun b => both fun c => both fun d => both fun e => [⟨a,b,c,d,e⟩]
  covers := by rintro ⟨_ | _,_ | _,_ | _,_ | _,_ | _⟩ <;> decide
  classify := classify
  world _ := env q
  pattern := pattern α q
  meaning := meaning q
  reader := reader p q

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  ScalarCall.certify? (cases_ p q) proc false q.arity

end Insert

end Vive.Core.Reference.Library.WordDeque
