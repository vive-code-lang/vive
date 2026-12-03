-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Slots

/-! The symbolic byte and accumulator labels track each
    selected arithmetic operation and its mathematical digit. -/
namespace Vive.Core.Reference.Library.Endian

open Adapter
private def pushed (i : Nat) : Key := if i=0 then .lit 0 else .ref (.part i)
private theorem push (x : Input t) (i) :
    (env .big t x).number (pushed i) = assembled .big x.val.data i <<< 8 := by cases i <;> rfl
private theorem addBE (x : Input t) (i) (lt : i<8) :
    let e := env .big t x
    IR.Bin.bor.eval (e.number (pushed i)) (e.scalar (.octet i)) = e.scalar (.acc (i+1)) := by
  dsimp only; rw [push]; exact big_add x.val.data lt
private theorem addLE (x : Input t) (i) (lt : i<8) :
    let e := env .little t x
    IR.Bin.bor.eval (e.number (accumulator i)) (e.scalar (.part i)) = e.scalar (.acc (i+1)) := by
  dsimp only; rw [accArg]; exact little_add x.val.data lt
private theorem small (h : i<8) : (bits i).toUInt64 % 64 = (bits i).toUInt64 := by
  have c := count h
  apply UInt64.mod_eq_of_lt
  rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (show bits i<2^64 by omega)]; exact c
private theorem raised (x : Input t) (h : i<8) :
    IR.Bin.shl.eval (x.val.data i).toUInt64 (bits i).toUInt64 = shifted .little x.val.data i := by
  rw [IR.Bin.eval,small h]; rfl
private theorem rest (x : Input t) (h : i<8) :
    IR.Bin.shr.eval (remaining x.val.value 0) (bits i).toUInt64 = remaining x.val.value i := by
  rw [initial,IR.Bin.eval,small h]; exact high _ h

def calculate (s : Format) (t : Route) (op : IR.Bin) (a b : Key) : Option (Calculation (env s t) op a b) :=
  match s,op,a,b with
  | .big,.shl,.ref (.acc i),.lit k =>
    if h : k=8 then some ⟨.ref (.part i),fun _ => by subst k; rfl⟩ else none
  | .little,.shl,.ref (.octet i),.lit k =>
    if h : k=(bits i).toUInt64 ∧ i<8 then some ⟨.ref (.part i),fun x => by obtain ⟨rfl,lt⟩ := h; exact raised x lt⟩ else none
  | .big,.bor,a,.ref (.octet i) =>
    if h : a=pushed i ∧ i<8 then some ⟨.ref (.acc (i+1)),fun x => by obtain ⟨rfl,lt⟩ := h; exact addBE x i lt⟩ else none
  | .little,.bor,a,.ref (.part i) =>
    if h : a=accumulator i ∧ i<8 then some ⟨.ref (.acc (i+1)),fun x => by obtain ⟨rfl,lt⟩ := h; exact addLE x i lt⟩ else none
  | _,.band,.ref (.rem i),.lit k =>
    if h : k=255 then some ⟨.ref (.digit i),fun x => by subst k; exact mask x.val.value i⟩ else none
  | _,.shr,.ref (.rem i),.lit k =>
    if h : k=8 then some ⟨.ref (.rem (i+1)),fun x => by subst k; exact shift x.val.value i⟩
    else if h : i=0 ∧ k=(bits (width t)).toUInt64 ∧ width t<8 then
      some ⟨.ref (.rem (width t)),fun x => by obtain ⟨rfl,rfl,lt⟩ := h; exact rest x lt⟩ else none
  | _,_,_,_ => none

end Vive.Core.Reference.Library.Endian
