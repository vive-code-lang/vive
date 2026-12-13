-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Prefix.Words
import Vive.Core.Reference.Library.Adapter.Formula.Reader

/-! A packet fits a single load or takes the final one to seven
    bytes from a wider view. Keep lengths below eight literal
    so the reader can fold the worker's checked offsets. -/
namespace Vive.Core.Reference.Library.UTF8.Prefix
open Adapter

abbrev Widths := Fin 8 × Fin 8
def width (n : Nat) : Fin 8 := ⟨min n 8 - 1,by omega⟩
def size (w : Widths) := w.1.val + 1
def count (w : Widths) := w.2.val + 1
def classify (x : Live) := (width x.val.r.len,width x.val.room)
abbrev Input := Sample classify
abbrev cur (x : Input w) := x.val.val

theorem bounds (x : Input w) : size w = min (cur x).r.len 8 ∧ count w = min (cur x).room 8 := by
  obtain ⟨⟨c,h⟩,rfl⟩ := x
  have le := c.completes
  change min c.r.len 8 - 1 + 1 = min c.r.len 8 ∧ min c.room 8 - 1 + 1 = min c.room 8
  omega

def frame (x : Cursor) (out : Option Value) :=
  #[Bytes.view x.r.view,word x.i.toUInt64,word x.room.toUInt64,out]
def spec (x : Live) : Call :=
  let v := x.val
  ⟨frame v none,v.r.mem,v.r.policy,0,true,frame v (word v.packet),v.r.mem⟩

inductive Mark where
  | pos | len | room | direct | tail | part (offset : Nat) (layout : ByteLayout)
  deriving DecidableEq

abbrev Term := Formula Mark
abbrev Frame := Template Term Unit
def fields (x : Cursor) : Mark → UInt64
  | .pos => x.i.toUInt64
  | .len => x.r.len.toUInt64
  | .room => x.room.toUInt64
  | .direct => field x.r x.i .u64be
  | .tail => field x.r (x.r.len-8) .u64be
  | .part i l => field x.r i l

def values (x : Input w) : Env Mark Unit :=
  {scalar := fields (cur x),object := fun _ => .byteView (cur x).r.view,
   policy := (cur x).r.policy,memory := fun _ => (cur x).r.mem}
def env (x : Input w) := Formula.adapt (values x)
def key (t : Term) : Symbol Term Unit := .word t.asNumber
def bounded (k : Nat) (m : Mark) : Term := if k=8 then .var m else .lit k.toUInt64
def slots (w : Widths) (out : Symbol Term Unit) : Frame :=
  #[.object (),key (.var .pos),key (bounded (count w) .room),out]
def shifted (t : Term) (n : Nat) := t <<< .lit (Endian.bits n).toUInt64
def pair (n : Nat) (l : ByteLayout) :=
  let last := n-l.bytes
  shifted (.var (.part 0 l)) last ||| .var (.part last l)
def packed (n : Nat) :=
  if n=8 then .var .tail
  else if 4≤n then pair n .u32be
  else if 2≤n then pair n .u16be
  else .var (.part 0 .u8)
def result (w : Widths) := if count w=8 then .var .direct else shifted (packed (size w)) (8-count w)

theorem numeric (x : Input w) (t : Term) : (env x).number t.asNumber = t.eval (fields (cur x)) :=
  Formula.asNumber_eq ..

private theorem shift (c : Cursor) (t : Term) (h : n<8) :
    (shifted t n).eval (fields c) = Bytes.Lanes.forward (t.eval (fields c)) n := by
  have small : (Endian.bits n).toUInt64 < 64 := UInt64.lt_iff_toNat_lt.mpr (by
    have lt := Endian.count h
    rw [UInt64.toNat_ofNat_of_lt' (show Endian.bits n < 2^64 by omega)]
    exact lt)
  simp only [shifted,Formula.eval_shl,Formula.eval_lit,IR.Bin.eval,UInt64.mod_eq_of_lt small]
  rfl

private theorem paired (c : Cursor) (l : ByteLayout) (h : c.r.len<8) :
    (pair c.r.len l).eval (fields c) = merge c.r l := by
  rw [pair,Formula.eval_bor,shift c _ (by omega)]
  rfl

private theorem assembled (x : Input w) : (packed (size w)).eval (fields (cur x)) = joined (cur x).r := by
  have facts := bounds x
  unfold packed joined
  by_cases long : 8≤(cur x).r.len
  · rw [if_pos (by omega),if_pos long]; rfl
  rw [if_neg (by omega),if_neg long,show size w=(cur x).r.len by omega]
  split
  · exact paired _ _ (by omega)
  split
  · exact paired _ _ (by omega)
  · rfl

private theorem packet (x : Input w) : (result w).eval (fields (cur x)) = (cur x).packet := by
  have facts := bounds x
  have pos : 0<(cur x).room := x.val.property
  unfold result
  split
  · change field _ _ .u64be = _
    rw [field,Bytes.Lanes.full,Cursor.packet,show (cur x).limit=8 from Nat.min_eq_right (by omega)]
    rfl
  · rw [shift _ _ (by omega),assembled,show count w=(cur x).room by omega]
    exact suffix (cur x) pos (by omega)

theorem sized (x : Input w) : (env x).number (bounded (size w) .len).asNumber = (cur x).r.len.toUInt64 := by
  have facts := bounds x
  rw [numeric,bounded]; split
  · rfl
  · rw [show size w=(cur x).r.len by omega]; rfl

def pattern (w : Widths) : Pattern Term Unit := ⟨slots w .vacant,true,slots w (key (result w)),0⟩

theorem meaning (w : Widths) (x : Input w) : (pattern w).eval (env x) = spec x.val := by
  have facts := bounds x
  have room : (env x).number (bounded (count w) .room).asNumber = (cur x).room.toUInt64 := by
    rw [numeric,bounded]; split
    · rfl
    · rw [show count w=(cur x).room by omega]; rfl
  simp only [pattern,Pattern.eval,slots,Env.slots,List.map_toArray,List.map_cons,List.map_nil,key,Env.value,room,numeric,packet]
  rfl

end Vive.Core.Reference.Library.UTF8.Prefix
