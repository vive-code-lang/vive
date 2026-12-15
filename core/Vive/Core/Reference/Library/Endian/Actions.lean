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
private def low (n i : Nat) : Key :=
  if i=0 then .lit 0 else if i=n then .ref (.acc n) else .ref (.low n i)

private theorem accumulated (s : Format) (x : Input t) (n i : Nat) :
    (env s t x).number (low n i) = assembled .little (ordered s x.val.data n) i := by
  unfold low;split
  · subst i;rfl
  · split
    · subst i;rfl
    · rfl

private theorem combine (s : Format) (x : Input t) (n i : Nat) (lt : i<8) :
    let e := env s t x
    IR.Bin.bor.eval (e.number (low n i)) (e.scalar (.raised n i)) = e.number (low n (i+1)) := by
  dsimp only;rw [accumulated,accumulated]
  exact little_add (ordered s x.val.data n) lt

private theorem small (h : i<8) : (bits i).toUInt64 % 64 = (bits i).toUInt64 := by
  have c := count h
  apply UInt64.mod_eq_of_lt
  rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (show bits i<2^64 by omega)]; exact c
private theorem raised (x : Input t) (s : Format) (j n) (h : j<n) (lt : index s n j < 8) :
    IR.Bin.shl.eval (x.val.data j).toUInt64 (bits (index s n j)).toUInt64 =
    (env s t x).scalar (.raised n (index s n j)) := by
  rw [IR.Bin.eval,small lt]
  change _ = (x.val.data (index s n (index s n j))).toUInt64 <<< _
  rw [inverse s h]

private theorem rest (x : Input t) (h : i<8) :
    IR.Bin.shr.eval (remaining x.val.value 0) (bits i).toUInt64 = remaining x.val.value i := by
  rw [initial,IR.Bin.eval,small h]; exact high _ h

def calculate (s : Format) (t : Route) (op : IR.Bin) (a b : Key) : Option (Calculation (env s t) op a b) :=
  match s,op,a,b with
  | .big,.shl,.ref (.acc i),.lit k =>
    if h : k=8 then some ⟨.ref (.part i),fun _ => by subst k; rfl⟩ else none
  | dir,.shl,.ref (.octet j),.lit k =>
    let n := width t
    let i := index dir n j
    if h : j<n ∧ i<8 ∧ k=(bits i).toUInt64 then
      some ⟨.ref (.raised n i),fun x => by rw [h.2.2];exact raised x dir j n h.1 h.2.1⟩ else none
  | .big,.bor,a,.ref (.octet i) =>
    if h : a=pushed i ∧ i<8 then some ⟨.ref (.acc (i+1)),fun x => by obtain ⟨rfl,lt⟩ := h; exact addBE x i lt⟩ else none
  | dir,.bor,a,.ref (.raised n i) =>
    if h : a=low n i ∧ i<8 then some ⟨low n (i+1),fun x => by rw [h.1];exact combine dir x n i h.2⟩ else none
  | _,.band,.ref (.rem i),.lit k =>
    if h : k=255 then some ⟨.ref (.digit i),fun x => by subst k; exact mask x.val.value i⟩ else none
  | _,.shr,.ref (.rem i),.lit k =>
    if h : k=8 then some ⟨.ref (.rem (i+1)),fun x => by subst k; exact shift x.val.value i⟩
    else
      let n := k.toNat/8
      if h : i=0 ∧ k=(bits n).toUInt64 ∧ n<8 then
        some ⟨.ref (.rem n),fun x => by rw [h.1,h.2.1]; exact rest x h.2.2⟩ else none
  | _,_,_,_ => none

end Vive.Core.Reference.Library.Endian
