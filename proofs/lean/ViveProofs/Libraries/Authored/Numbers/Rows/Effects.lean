-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Code
import ViveProofs.Libraries.Authored.Numbers.Rows.Memory

/-! The loop reads one original field, calls the scalar
    conversion and writes its bounded result. Every scaled
    index fits a word by the preflight equalities. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers.Rows
open Reference Reference.Library

variable {r : Windows} {f : Format} {i : Nat} {t : Scratch}
local notation "m" => r.image f i
local notation "op" => runOp r.policy
theorem test (h : i≤r.count f) : op (r.form f i t) m (.cmp .lt (.reg 10) (.reg 2))=
    .ok ⟨decide (i<r.count f),r.form f i t,m⟩ := by
  rw [←cmp_lt (Nat.lt_of_le_of_lt h (r.count_size f)) (r.count_size f)];rfl
theorem select_ : op (r.form f i t) m (.set 9 (.reg 10))=.ok ⟨true,r.pos f i t,m⟩ := rfl
private theorem address (h : i<2^64) (slot : readArg s (.reg 10)=.ok i.toUInt64) :
    op s m (scale d big)=.ok ⟨true,s.set! d (val (i*Format.bytes big)),m⟩ := by
  have b : readArg s (.lit (Format.shift big))=.ok (Format.shift big) := rfl
  simp only [scale,runOp,slot,b,scaled big h,bind,Except.bind,pure,Except.pure];rfl
theorem source (ok : i<r.count f) : op (r.pos f i t) m (scale 12 (!f.small))=.ok ⟨true,r.offset f i t,m⟩ := by
  have slot : readArg (r.pos f i t) (.reg 10)=.ok i.toUInt64 := rfl
  rw [address (Nat.lt_trans ok (r.count_size f)) slot];rfl
theorem fetched (ready : r.ready f) (ok : i<r.count f) :
    op (r.offset f i t) m (.byteLoad 11 1 (.reg 12) f.read)=.ok ⟨true,r.got f i t none,m⟩ := by
  have buf : readByteView (r.offset f i t) 1=.ok r.src := rfl
  have idx : readArg (r.offset f i t) (.reg 12)=.ok (i*f.input).toUInt64 := rfl
  have v := r.input f ready ok
  have fit : i*f.input<2^64 := by have := r.srcSize;omega
  have room : ¬i*f.input+f.read.bytes>r.src.length := Nat.not_lt.mpr v
  simp only [runOp,buf,idx,UInt64.toNat_ofNat_of_lt' fit,room,↓reduceIte,r.original ready ok,bind,Except.bind,pure,Except.pure];rfl
theorem received : op (r.got f i t (r.wrote f i)) m (.set 13 (.reg 14))=.ok ⟨true,r.copied f i t (r.wrote f i),m⟩ := rfl
theorem clear_ : op (r.copied f i t (r.wrote f i)) m (.clear 14)=.ok ⟨true,r.copied f i t none,m⟩ := rfl
theorem dest (ok : i<r.count f) :
    op (r.copied f i t none) m (scale 15 f.small)=.ok ⟨true,r.stored f i,m⟩ := by
  have slot : readArg (r.copied f i t none) (.reg 10)=.ok i.toUInt64 := rfl
  rw [address (Nat.lt_trans ok (r.count_size f)) slot];rfl
theorem wrote (ready : r.ready f) (ok : i<r.count f) :
    op (r.stored f i) m (.byteStore 0 (.reg 15) (.reg 13) f.write)=.ok ⟨true,r.stored f i,r.image f (i+1)⟩ := by
  have buf : readByteView (r.stored f i) 0=.ok r.dst := rfl
  have idx : readArg (r.stored f i) (.reg 15)=.ok (i*f.output).toUInt64 := rfl
  have val_ : readArg (r.stored f i) (.reg 13)=.ok (r.convert f i) := rfl
  have v := r.output f ready ok
  have fit : i*f.output<2^64 := by have := r.dstSize;omega
  have room : (i*f.output).toUInt64.toNat+f.write.bytes≤r.dst.length := by rw [UInt64.toNat_ofNat_of_lt' fit];exact v
  simpa only [Windows.image,UInt64.toNat_ofNat_of_lt' fit] using
    RepeatedStores.run_store_field (layout:=f.write) (policy:=r.policy) («m»:=r.image f i) buf idx val_ room (f.stored _)
theorem bump :
    op (r.stored f i) (r.image f (i+1)) (.bin .add 10 (.reg 10) (.lit 1))=
      .ok ⟨true,r.form f (i+1) (r.done f i),r.image f (i+1)⟩ := by
  have a : readArg (r.stored f i) (.reg 10)=.ok i.toUInt64 := rfl
  have b : readArg (r.stored f i) (.lit 1)=.ok 1 := rfl
  have eq : IR.Bin.add.eval i.toUInt64 1=(i+1).toUInt64 := by simp [IR.Bin.eval]
  simp only [runOp,a,b,eq,bind,Except.bind,pure,Except.pure];rfl
end Numbers.Rows

end ViveProofs.Libraries.Authored
