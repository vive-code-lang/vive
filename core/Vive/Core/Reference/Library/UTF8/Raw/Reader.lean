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
private def primitive (k : Phase) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (env (k:=k)) op f m) :=
  match op with
  | .len dst i =>
    if h : f.object? i = some () then
      some ⟨true,f.set! dst (reg .len),m,fun x => by
        have live : liveAt ((env x).slots f) i = .ok (.byteView x.cur.r.view) := (env x).held h
        simp only [runOp,readLength,live,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    else none
  | _ => none

private def reader (p : Checked) (k : Phase) : Reader (env (k:=k)) p where
  worker := worker p k
  primitive := primitive k
  compare op a b := match k,op,a,b with
    | .stop,.eq,.ref .pos,.ref .len => some ⟨true,fun x => (equal x.cur).trans (decide_eq_true x.known)⟩
    | .visit _,.eq,.ref .pos,.ref .len =>
      some ⟨false,fun x => (equal x.cur).trans (decide_eq_false (Nat.ne_of_gt x.known.1))⟩
    | _,_,_,_ => none
  calculate op a b := match op,a,b with
    | .sub,.ref .len,.ref .pos => some ⟨.ref .room,fun x => room x.cur⟩
    | .add,.ref .pos,.ref .used => some ⟨.ref .next,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_ => none

private def checker (p : Checked) : Flow.Flexible scheme p := ⟨phases,covers,reader p,sound⟩
abbrev Worker (p : Checked) (q : CheckedProc) := Implementation spec p q
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 4) (x : Request) :
    (spec x).runs p q ((price c.rate).bound x.len) := by
  have h := c.runs (entered x)
  have n : c.rate*scheme.invariant.potential (entered x) = (price c.rate).bound x.len := by
    change c.rate*(x.len+2) = c.rate*2+c.rate*x.len
    rw [Nat.mul_add,Nat.add_comm]
  unfold Flow.Invariant.run at h
  rw [n,show scheme.invariant.result (entered x)=out (Cursor.start x) from rfl,out,Cursor.starts] at h
  unfold Call.runs; rw [Machine.frame,entry_vacant_locals vac]; exact h

def raw? (p : Checked) (q : CheckedProc) : Option (Worker p q) := do
  if v : VacantLocals q 4 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run c v⟩
  none

end Vive.Core.Reference.Library.UTF8.Raw
