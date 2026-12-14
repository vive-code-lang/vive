-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Raw.Calls

/-! Link the checked instruction loops and their nested calls.
    The cost bound is affine in the length of the borrowed view. -/
namespace Vive.Core.Reference.Library.UTF8.Raw

open Adapter
private theorem equal (v : Cursor) : IR.Cmp.eq.eval v.i.toUInt64 v.r.len.toUInt64 = decide (v.room=0) := by
  have le := v.le
  have fit : v.r.len<2^64 := v.r.sized
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit,
    UInt64.toNat_ofNat_of_lt' v.pos_fit,Cursor.room]
  omega
private theorem room (v : Cursor) : IR.Bin.sub.eval v.r.len.toUInt64 v.i.toUInt64 = v.room.toUInt64 := by
  have e := congrArg Nat.toUInt64 v.completes
  simp only [UInt64.ofNat_add] at e
  rw [IR.Bin.eval,←e,UInt64.add_comm,UInt64.add_sub_cancel]
private theorem wide (x : Input (.enter a)) : IR.Cmp.le.eval 8 x.cur.r.len.toUInt64 = decide (a≠.short) := by
  rw [←x.known.2.1]
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' x.cur.r.sized]
  rfl
private theorem short (x : Input (.enter a)) : IR.Cmp.lt.eval x.cur.r.len.toUInt64 8 = decide (a=.short) := by
  have h := Bool.eq_iff_iff.mp (wide x)
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,decide_eq_true_eq] at h ⊢
  simpa using not_congr h
private theorem all (x : Input (.enter (.scan b))) :
    IR.Cmp.eq.eval (ASCII.stop x.cur.r).toUInt64 x.cur.r.len.toUInt64 = b := by
  refine Eq.trans ?_ x.known.2.2.2
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.cur.r.sized,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (ASCII.limit _) x.cur.r.sized)]

private def primitive (k : Phase) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (env (k:=k)) op f m) :=
  match k,op with
  | _,.len dst i =>
    if h : f.object? i = some () then
      some ⟨true,f.set! dst (reg .len),m,fun x => by
        have live : liveAt ((env x).slots f) i = .ok (.byteView x.cur.r.view) := (env x).held h
        simp only [runOp,readLength,live,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    else none
  | .enter a,.byteLoad dst i n .u64le =>
    if h : a≠.short ∧ f.object? i = some () ∧ f.number? n = some (.lit 0) then
      some ⟨true,f.set! dst (reg .first),m,fun x => by
        have live : liveAt ((env x).slots f) i = .ok (.byteView x.cur.r.view) := (env x).held h.2.1
        have view : readByteView ((env x).slots f) i = .ok x.cur.r.view := by rw [readByteView,live]; rfl
        have arg : readArg ((env x).slots f) n = .ok 0 := (env x).arg h.2.2
        have le : 8≤x.cur.r.len := of_decide_eq_true (x.known.2.1.trans (decide_eq_true h.1))
        have fits_ : ¬(0:UInt64).toNat+ByteLayout.u64le.bytes>x.cur.r.view.length := Nat.not_lt.mpr le
        simp only [runOp,view,arg,bind,Except.bind,if_neg fits_,Env.put]; rfl⟩
    else none
  | _,_ => none

private def reader (p : Checked) (k : Phase) : Reader (env (k:=k)) p where
  worker := worker p k
  primitive := primitive k
  compare op a b := match k,op,a,b with
    | .enter e,.lt,.ref .len,.lit n =>
      if h : n=8 then some ⟨decide (e=.short),fun x => by subst n; exact short x⟩ else none
    | .enter e,.le,.lit n,.ref .len =>
      if h : n=8 then some ⟨decide (e≠.short),fun x => by subst n; exact wide x⟩ else none
    | .enter .mixed,.eq,.ref .mask,.lit n =>
      if h : n=0 then some ⟨false,fun x => by subst n; exact beq_eq_false_iff_ne.mpr x.known.2.2⟩ else none
    | .enter (.scan _),.eq,.ref .mask,.lit n =>
      if h : n=0 then some ⟨true,fun x => by subst n; exact beq_iff_eq.mpr x.known.2.2.1⟩ else none
    | .enter (.scan b),.eq,.ref .count,.ref .len => some ⟨b,all⟩
    | .stop,.eq,.ref .pos,.ref .len => some ⟨true,fun x => (equal x.cur).trans (decide_eq_true x.known)⟩
    | .visit _,.eq,.ref .pos,.ref .len =>
      some ⟨false,fun x => (equal x.cur).trans (decide_eq_false (Nat.ne_of_gt x.known.1))⟩
    | _,_,_,_ => none
  calculate op a b := match op,a,b with
    | .band,.ref .first,.lit n =>
      if h : n=Bytes.Lanes.high then some ⟨.ref .mask,fun _ => by subst n; rfl⟩ else none
    | .band,.ref .count,.lit n =>
      if h : n=0xfffffffffffffff8 then some ⟨.ref .aligned,fun _ => by subst n; rfl⟩ else none
    | .sub,.ref .len,.ref .pos => some ⟨.ref .room,fun x => room x.cur⟩
    | .add,.ref .pos,.ref .used => some ⟨.ref .next,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_ => none

private def checker (p : Checked) : Flow.Flexible scheme p := ⟨phases,covers,reader p,sound⟩
abbrev Worker (p : Checked) (q : CheckedProc) := Implementation spec p q
private def price (rate : Nat) : Cost := ⟨rate*2,rate*2⟩
private theorem run (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 7) (x : Request) :
    (spec x).runs p q ((price c.rate).bound x.len) := by
  have h := c.runs (entered x)
  have n : c.rate*scheme.invariant.potential (entered x) = (price c.rate).bound x.len := by
    change c.rate*(x.len+(x.len+2)) = c.rate*2+c.rate*2*x.len
    rw [Nat.mul_assoc,Nat.two_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega
  unfold Flow.Invariant.run at h
  rw [n,show scheme.invariant.result (entered x)=out (Cursor.start x) from rfl,out,Cursor.starts] at h
  unfold Call.runs; rw [Machine.frame,entry_vacant_locals vac]; exact h

def raw? (p : Checked) (q : CheckedProc) : Option (Worker p q) := do
  if v : VacantLocals q 7 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run c v⟩
  none

end Vive.Core.Reference.Library.UTF8.Raw
