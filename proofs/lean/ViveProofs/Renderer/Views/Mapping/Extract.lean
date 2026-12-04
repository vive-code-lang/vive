-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Identity

/-! The selected byte is the low octet of the shifted word. The
    residual helper first writes the shifted word and then its
    narrowed value through the sample pointer. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
open Core.Native.ScalarC.Workers (wordBinary)
open Paint (slot)
variable {k : Kernel find} {x y : UInt64}

def right (x y : UInt64) := x >>> (y % 64)
def pickByte (x y : UInt64) := (right x y).toUInt8.toUInt64

private theorem shiftValue (left : word? vars lhs = some 0) (cap : word? vars rhs = some 1) (dst : word? vars p = some 0)
    (first_ : readWord s 0 = some x) (second_ : readWord s 1 = some y) (room : 0 < s.size) :
    compute vars s p (wordBinary .shr (Counted.operand lhs) (Counted.operand rhs)) = some (slot s 0 (right x y)) := by
  have a := Renderer.Views.cell left first_
  have b := Renderer.Views.cell cap second_
  have v : value (lookup vars s) (wordBinary .shr (Counted.operand lhs) (Counted.operand rhs)) = some (right x y) :=
    integer ((eval_binary .shr a (Words.eval_masked b)).trans (Words.shr _ _))
  unfold compute
  rw [v,Option.some_bind]
  exact Paint.storeSlot dst room

private theorem maskedValue (dst : word? vars p = some 0) (first_ : readWord s 0 = some x) (room : 0 < s.size) :
    compute vars s p (Copy.octet p) = some (slot s 0 x.toUInt8.toUInt64) := by
  unfold compute
  rw [octet (Renderer.Views.cell dst first_),Option.some_bind]
  exact Paint.storeSlot dst room

private theorem space : 0 < (loadedArgs k x (some y)).size := by
  simp [loadedArgs,C.Views.initial,inherit,arguments]
  omega

private theorem current (ok : 0 < s.size) : readWord (slot s 0 x) 0 = some x := by simp [readWord,slot,ok]
private theorem retained : readWord (slot s 0 x) 1 = readWord s 1 := by simp [readWord,slot]

def atResult (k : Kernel find) (x y : UInt64) := slot (slot (loadedArgs k x (some y)) 0 (right x y)) 0 (pickByte x y)

theorem extract (shape : extractor k) : k.invoke x (some y) = ⟨3,some (true,atResult k x y)⟩ := by
  unfold extractor at shape
  split at shape
  · rename_i d a b d' e code
    obtain ⟨rfl,rfl,left,cap,dst⟩ := shape
    let s := loadedArgs k x (some y)
    let out := slot s 0 (right x y)
    have one := shiftValue left cap dst (s:=s) (x:=x) (y:=y) readFirst readSecond space
    have more : 0 < out.size := by simpa [out,slot] using (space (k:=k) (x:=x) (y:=y))
    have two := maskedValue dst (s:=out) (x:=right x y) (current space) more
    unfold wordBinary Core.Native.ScalarC.Workers.masked Counted.operand at one
    unfold out at two
    change k.code.apply _ s = _
    simp only [Tree.apply,code,one,two,Timed.next]
    rfl
  · contradiction

theorem pickedByte {f : Method find w p} (pointer : f.first) (shape : extractor f.kernel) :
    f.apply x (some y) = ⟨3,some (unedited (pickByte x y) (some y))⟩ := by
  have first_ : readWord (atResult f.kernel x y) 0 = some (pickByte x y) := by
    apply current
    simpa [slot] using space (k:=f.kernel) (x:=x) (y:=y)
  have second_ : readWord (atResult f.kernel x y) 1 = some y := by simp [atResult,retained,readSecond]
  simp [Method.apply,extract shape,exchange,returned,pointer,first_,second_,unedited]

end ViveProofs.Renderer.Views.Mapping
