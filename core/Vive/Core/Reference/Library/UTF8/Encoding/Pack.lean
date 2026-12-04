-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Encoding.Parts
import Vive.Core.Reference.Library.UTF8.Characters.Fields

/-! Combine the selected worker’s shifts, masks and unions into
    the left-aligned canonical UTF-8 field. -/
namespace Vive.Core.Reference.Library.UTF8.Encoding

open Collection (Input evaluate index)
open Characters.Plan (Word shift band combine)
open Bytes
namespace Plan
def rest (x : Word) : Nat → Word
  | 0 => x
  | k+1 => .bin .shr (rest x k) 6
def fragment (w : Width) (x : Word) (i : Nat) :=
  let v := rest x (pos w i)
  if i=0 then v else band v 63
def placed (w : Width) (x : Word) (i : Nat) := shift (fragment w x i) (Endian.bits (7-i))
def fields (w : Width) (x : Word) : Nat → Word
  | 0 => placed w x 0
  | k+1 => combine (fields w x k) (placed w x (k+1))
def assemble (w : Width) (x : Word) :=
  let v := fields w x (w.size-1)
  if w=.one then v else combine v (.lit (mask w))
end Plan
def wire (n : Nat) := Bytes.Lanes.buffer (bytes n) (len n)
variable {r : Input} {x : Word} {w : Width}
private theorem rest (r : Input) (x : Word) (k : Nat) : index r (Plan.rest x k)=index r x/(64^k) := by
  induction k with
  | zero => simp [Plan.rest]
  | succ k ih =>
    change (evaluate r (Plan.rest x k) >>> (6:Nat).toUInt64).toNat=_
    rw [Endian.shifting (by decide)]
    change index r (Plan.rest x k)/64=_
    rw [ih,Nat.div_div_eq_div_mul,Nat.pow_succ]
private theorem fragment (r : Input) (x : Word) (w : Width) (i : Nat) :
    index r (Plan.fragment w x i)=digit w (index r x) i := by
  unfold Plan.fragment digit
  split
  · exact rest ..
  · rw [index,Characters.band,UInt64.toNat_and]
    change (index r (Plan.rest x (pos w i)) &&& (2^6-1))=_
    rw [rest,Nat.and_two_pow_sub_one_eq_mod]
private theorem placed (h : w.fits (index r x)) (i : Nat) :
    evaluate r (Plan.placed w x i)=Bytes.Lanes.forward (payload w (index r x) i).toUInt64 (7-i) := by
  have v : evaluate r (Plan.fragment w x i)=(payload w (index r x) i).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64,payload,UInt8.toNat_ofNat_of_lt' (payload_fit w h i)]
    exact fragment r x w i
  rw [Plan.placed,Characters.shift,v]; rfl
private theorem fills (h : w.fits (index r x)) (lt : i<8) :
    evaluate r (Plan.fields w x i)=Bytes.Lanes.buffer (payload w (index r x)) (i+1) := by
  induction i with
  | zero =>
    rw [Plan.fields,placed h,←Bytes.Lanes.append _ lt,Bytes.Lanes.blank,UInt64.zero_or]
  | succ i ih =>
    rw [Plan.fields,Characters.combine,ih (by omega),placed h,Bytes.Lanes.append _ lt]
theorem assembled (h : w.fits (index r x)) :
    evaluate r (Plan.assemble w x)=Bytes.Lanes.buffer (fun i => (raw w (index r x) i).toUInt8) w.size := by
  have n := count w
  have e := fills h (i:=w.size-1) (by omega)
  rw [Nat.sub_add_cancel n.1] at e
  rw [←merged w h,Plan.assemble]
  split
  · subst w; rw [e,mask,UInt64.or_zero]
  · rw [Characters.combine,e]; rfl
theorem emitted (h : unicode (index r x)) : evaluate r (Plan.assemble (shape (index r x)) x)=wire (index r x) := assembled (fit h)
theorem byteAt (h : i<len n) : Bytes.Lanes.bytes (wire n) i=bytes n i :=
  Bytes.Lanes.load _ (Nat.le_trans (count _).2 (by decide)) h
theorem leading (h : unicode n) : Scalar (Bytes.Lanes.bytes (wire n)) (len n) := by
  have same : Agree (Bytes.Lanes.bytes (wire n)) (bytes n) (len n) := fun _ h => byteAt h
  rw [←probe_valid,same.probe]; exact probe_valid.mpr (scalar h)

theorem padded (h : i<8) : Bytes.Lanes.bytes (wire n) i=bytes n i := by
  by_cases in_ : i<len n
  · exact byteAt in_
  have lo := (count (shape n)).1
  have nz : i≠0 := by unfold len at in_; omega
  change Bytes.Lanes.lane (Bytes.Lanes.buffer _ _) (7-i)=_
  rw [Bytes.Lanes.raw _ _ (by omega),show 7-(7-i)=i by omega,if_neg in_]
  simp [bytes,raw,nz,show ¬i<(shape n).size from in_]
theorem readback (h : unicode n) : codePoint (Bytes.Lanes.bytes (wire n))=n := by
  unfold codePoint head
  rw [padded (by decide),padded (by decide),padded (by decide),padded (by decide)]
  exact decoded h

end Vive.Core.Reference.Library.UTF8.Encoding
