-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Size.Workers

/-! Reserve checks the carry before doing any allocation. Shrink selects
    the larger of the minimum and the live count on an active request. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Size

open Adapter
variable {q : Operation} {s : Status}

private theorem carry {n m : Nat} (nf : n < 2^64) (mf : m < 2^64) :
    IR.Cmp.le.eval n.toUInt64 (n+m).toUInt64 = decide (n+m < 2^64) := by
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' nf,UInt64.toNat_ofNat']
  omega

private theorem activate (x : Sample .reserve s) :
    IR.Cmp.le.eval x.val.table.len.toUInt64 x.val.need.toUInt64 = s.active := by
  rw [active x]
  exact carry x.val.len_fit x.val.count_fit

private theorem shrinks (x : Sample q s) (mode : q ≠ .reserve) :
    IR.Cmp.lt.eval ((env x).number (arg q)) x.val.table.capacity.toUInt64 = s.active := by
  rw [active x,counted,cmp_lt x.val.count_fit x.val.capacity_fit,Request.active,if_neg mode]

private theorem bigger (x : Sample q s) :
    IR.Cmp.lt.eval x.val.table.len.toUInt64 ((env x).number (arg q)) = s.prefer := by
  rw [counted,cmp_lt x.val.len_fit x.val.count_fit,prefer]

private def compare (q : Operation) (s : Status) (f : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env (q := q) (s := s)) f a b) := match f,a,b with
  | .le,.ref .count,.ref .need =>
    if h : q = .reserve then some ⟨s.active,fun x => by subst q; exact activate x⟩ else none
  | .lt,a,.ref .capacity =>
    if h : q ≠ .reserve ∧ a = arg q then some ⟨s.active,fun x => by rw [h.2]; exact shrinks x h.1⟩ else none
  | .lt,.ref .count,b =>
    if h : b = arg q then some ⟨s.prefer,fun x => by rw [h]; exact bigger x⟩ else none
  | _,_,_ => none

private def calculate (q : Operation) (s : Status) (f : IR.Bin) (a b : Number Mark) :
    Option (Calculation (env (q := q) (s := s)) f a b) := match f,a,b with
  | .add,.ref .mask,.lit v =>
    if h : v = 1 then some ⟨.ref .width,fun x => by subst v; exact UInt64.sub_add_cancel ..⟩ else none
  | .shr,.ref .width,.lit v =>
    if h : v = 2 then some ⟨.ref .quarter,fun _ => by subst v; rfl⟩ else none
  | .sub,.ref .width,.ref .quarter => some ⟨.ref .capacity,fun x => room_op x.val.valid.layout.fits⟩
  | .add,.ref .count,.ref .arg =>
    if h : q = .reserve then some ⟨.ref .need,fun x => by
      subst q
      change x.val.table.len.toUInt64+x.val.argument = (x.val.table.len+x.val.argument.toNat).toUInt64
      simp⟩ else none
  | _,_,_ => none

private def primitive (q : Operation) (s : Status) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (q := q) (s := s)) op f m) := match op with
  | .slen dst i =>
    if h : f.object? i = some (.atom false) then
      some ⟨true,f.set! dst (.word (.ref .count)),m,fun x => by
        have live : liveAt ((env x).slots f) i = .ok x.val.table.storage := (env x).held h
        simp only [runOp,Table.indexed live,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    else none
  | op => structured? values op f m

def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Status) : Reader (env (q := q) (s := s)) p where
  worker := worker? p q s
  compare := compare q s
  calculate := calculate q s
  primitive := primitive q s

end Size

end Vive.Core.Reference.Library.WordMap
