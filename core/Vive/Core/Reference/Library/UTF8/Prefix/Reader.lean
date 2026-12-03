-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Prefix.Slots

/-! Check the full-word load and all short packet widths by
    following the selected bounded loops through their last
    byte, with no out-of-range access. -/
namespace Vive.Core.Reference.Library.UTF8.Prefix

open Adapter
private theorem wide (x : Input w) : IR.Cmp.le.eval 8 (cur x).room.toUInt64 = decide (size w=8) := by
  have n : min (cur x).room 8 = size w := width x
  simp only [IR.Cmp.eval,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' (cur x).room_fit]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]; change 8 ≤ (cur x).room ↔ _; omega
private theorem small (x : Input w) (h : size w < 8) (ok : i ≤ size w) :
    IR.Cmp.eq.eval ((cur x).i+i).toUInt64 (cur x).r.len.toUInt64 = decide (i=size w) := by
  have a := short x h
  have e := (cur x).completes
  have b : (cur x).r.len < 2^64 := (cur x).r.sized
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' b,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (le x ok) b)]
  omega

private theorem view (x : Input w) (f : Frame) (src : f.object? i = some ()) :
    readByteView ((env x).slots f) i = .ok (cur x).r.view := by
  have held : liveAt ((env x).slots f) i = .ok (.byteView (cur x).r.view) := (env x).held src
  rw [readByteView,held]; rfl
private theorem load (x : Input w) (f : Frame) (src : f.object? i=some ()) (a : f.number? idx=some (.ref (.pos j))) (lt : j<size w) :
    runOp policy ((env x).slots f) (cur x).r.mem (.byteLoad dst i idx .u8) =
      .ok ⟨true,(env x).slots (f.set! dst (reg (.byte j))),(cur x).r.mem⟩ := by
  have arg : readArg ((env x).slots f) idx = .ok ((cur x).i+j).toUInt64 := (env x).arg a
  rw [Bytes.load (cur x).r.sized (inside x lt) (view x f src) arg,Env.put]; rfl

private theorem full (x : Input w) (f : Frame) (src : f.object? i=some ())
    (a : f.number? idx=some (.ref (.pos 0))) (h : size w=8) :
    runOp policy ((env x).slots f) (cur x).r.mem (.byteLoad dst i idx .u64be) =
      .ok ⟨true,(env x).slots (f.set! dst (reg (.acc (size w)))),(cur x).r.mem⟩ := by
  have arg : readArg ((env x).slots f) idx = .ok (cur x).i.toUInt64 := (env x).arg a
  have room : ¬ (cur x).i+ByteLayout.u64be.bytes > (cur x).r.view.length := Nat.not_lt.mpr (le x (show 8 ≤ size w by omega))
  simp only [runOp,view x f src,arg,UInt64.toNat_ofNat_of_lt' (cur x).pos_fit,if_neg room,bind,Except.bind,pure,Except.pure,
    Env.put,Bytes.Lanes.full,h]; rfl

private def primitive (w : Width) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (w := w)) op f m) :=
  match op with
  | .byteLoad dst i a .u8 =>
    match e : f.number? a with
    | some (.ref (.pos j)) =>
      if h : f.object? i=some () ∧ j<size w then
        some ⟨true,f.set! dst (reg (.byte j)),m,fun x => load x f h.1 e h.2⟩ else none
    | _ => none
  | .byteLoad dst i a .u64be =>
    if h : f.object? i=some () ∧ f.number? a=some (.ref (.pos 0)) ∧ size w=8 then
      some ⟨true,f.set! dst (reg (.acc (size w))),m,fun x => full x f h.1 h.2.1 h.2.2⟩ else none
  | _ => none

private theorem shift (x : Input w) (j) :
    IR.Bin.shl.eval ((cur x).data j).toUInt64 (Endian.bits (7-j)).toUInt64 =
    Bytes.Lanes.forward ((cur x).data j).toUInt64 (7-j) := by
  have n := Endian.count (i := 7-j) (by omega)
  rw [IR.Bin.eval,UInt64.mod_eq_of_lt (by
    rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (show Endian.bits (7-j)<2^64 by omega)]; exact n)]
  rfl
private theorem update (x : Input w) (h : i<8) :
    IR.Bin.bor.eval ((env x).number (accumulator i)) ((env x).scalar (.shifted i)) = (env x).scalar (.acc (i+1)) := by
  rw [acc]; exact Bytes.Lanes.append _ h
private theorem inc (x : Input w) (i) :
    IR.Bin.add.eval ((cur x).i+i).toUInt64 1 = ((cur x).i+(i+1)).toUInt64 :=
  (UInt64.ofNat_add ..).symm

private def paths (p : Checked) : Cases spec Width Mark Unit p where
  all := List.finRange 8
  covers := by decide +kernel
  classify := classify
  world _ := env
  pattern := pattern
  meaning := meaning
  reader w := {
    trips := size w
    primitive := primitive w
    compare := fun op a b => match op,a,b with
      | .le,.lit k,.ref .room => if h : k=8 then some ⟨decide (size w=8),fun x => by subst k; exact wide x⟩ else none
      | .eq,.ref (.pos j),.ref .len => if h : size w<8 ∧ j ≤ size w then some ⟨decide (j=size w),fun x => small x h.1 h.2⟩ else none
      | _,_,_ => none
    calculate := fun op a b => match op,a,b with
      | .shl,.ref (.byte j),.lit k =>
        if h : k=(Endian.bits (7-j)).toUInt64 then some ⟨.ref (.shifted j),fun x => by subst k; exact shift x j⟩ else none
      | .bor,and_,.ref (.shifted j) =>
        if h : and_ = accumulator j ∧ j<8 then some ⟨.ref (.acc (j+1)),fun x => by obtain ⟨rfl,lt⟩ := h; exact update x lt⟩ else none
      | .add,.ref (.pos j),.lit k => if h : k=1 then some ⟨.ref (.pos (j+1)),fun x => by subst k; exact inc x j⟩ else none
      | _,_,_ => none }

abbrev Worker (p : Checked) (proc : CheckedProc) := Implementation spec p proc
def raw? (p : Checked) (proc : CheckedProc) : Option (Worker p proc) := (paths p).certify? proc

end Vive.Core.Reference.Library.UTF8.Prefix
