-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Fields
import Vive.Core.Reference.Library.UTF8.Encoding.Pack

/-! A UTF-16 code unit is a 16-bit unsigned number, including
    surrogate values. The checked constructor stores its two
    base-256 digits. The reader returns their numerical value. -/
namespace Vive.Core.Reference.Library.UTF16

open Collection (Input Scalar Term evaluate index bits arg octet tuple)
open UTF8.Characters.Plan (band shift combine)
open Adapter (Diagram)
def unit (n : Nat) := Value.record [.octet n.toUInt8,.octet (n/256).toUInt8]
def top (x : Scalar) : Scalar := .bin .shr x 8
def bottom (x : Scalar) := band x 255
def term (x : Scalar) := tuple [octet (bottom x),octet (top x)]
def accepts (x : Scalar) (y z : Collection.Tree α) :=
  Diagram.branch (Collection.Question.cmp .lt (top x) 256) (.branch (.cmp .lt (bottom x) 256) y z) z
theorem upper (r : Input) (x : Scalar) : index r (top x)=index r x/256 := Endian.shifting (n:=8) (by decide) _
theorem lower (r : Input) (x : Scalar) : index r (bottom x)=index r x%256 := by
  rw [bottom,index,UTF8.Characters.band,UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod (index r x) 8
theorem supplied (r : Input) (x : Scalar) : Collection.value r (term x)=unit (index r x) := by
  have a : (evaluate r (bottom x)).toUInt8=(index r x).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8,UInt8.toNat_ofNat']
    change index r (bottom x)%256=index r x%256; rw [lower,Nat.mod_mod]
  have b : (evaluate r (top x)).toUInt8=(index r x/256).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8,UInt8.toNat_ofNat']
    exact congrArg (·%256) (upper r x)
  change Value.record [.octet (evaluate r (bottom x)).toUInt8,.octet (evaluate r (top x)).toUInt8]=_
  rw [a,b]; rfl
theorem accepts_eq (r : Input) (x : Scalar) (y z : Collection.Tree α) :
    (accepts x y z).eval (Collection.Question.test r)=(if index r x<65536 then y else z).eval (Collection.Question.test r) := by
  have small : index r (bottom x)<256 := by rw [lower]; omega
  have fit : (index r (top x)<256)=(index r x<65536) := by rw [upper]; apply propext; omega
  simp only [accepts,Diagram.eval,Collection.Laws.lt,show index r 256=256 from rfl,small,fit,decide_eq_true_eq,↓reduceIte]
  split <;> rfl

namespace Units
def n := arg "n"
def cast := Collection.readOnly [bits n] 1 (accepts n (Collection.yes [term n]) Collection.no)
theorem cast_eq (r : Input) :
    cast.spec r=Collection.Laws.observed r [bits n] 1 (if index r n<65536 then some [unit (index r n)] else none) := by
  unfold cast; rw [Collection.Laws.read,accepts_eq]
  split <;> simp [Collection.yes,Collection.no,Diagram.eval,supplied]
def a := arg "low"
def b := arg "high"
def value := tuple [octet a,octet b]
def source (shared : Bool) := if shared then value.ref else value
def packed := combine (shift (Collection.Octet.wide b) 8) (Collection.Octet.wide a)
def read (shared : Bool) := Collection.readOnly [source shared] 1 (Collection.yes [bits packed])
def encode (r : Input) (v : Nat) := {r with scalar:=fun k => if k="low" then v.toUInt64 else (v/256).toUInt64}
theorem represents (r : Input) (v : Nat) : Collection.value (encode r v) value=unit v := by
  change Value.record [.octet v.toUInt64.toUInt8,.octet (v/256).toUInt64.toUInt8]=_
  simp [unit]
theorem number (r : Input) (h : v<65536) : evaluate (encode r v) packed=v.toUInt64 := by
  let hi := (v/256).toUInt8.toUInt64
  let lo := v.toUInt8.toUInt64
  have top_ : hi.toNat=v/256 := by simp [hi,UInt8.toNat_ofNat']; omega
  have low_ : lo.toNat=v%256 := by simp [lo,UInt8.toNat_ofNat']
  have sum : 2^8*hi.toNat+lo.toNat=v := by rw [top_,low_]; omega
  have eq := Endian.join (n:=8) hi lo (by decide) (by rw [low_]; omega) (by rw [sum]; omega)
  rw [sum] at eq
  change ( ((v/256).toUInt64.toUInt8.toUInt64 <<< 8) ||| v.toUInt64.toUInt8.toUInt64 )=_
  simpa [hi,lo] using eq
theorem recovered (r : Input) (h : v<65536) :
    (read shared).spec (encode r v)=Collection.Laws.observed (encode r v) [source shared] 1 (some [.word v.toUInt64]) := by
  unfold read; rw [Collection.Laws.read]
  simp [Collection.yes,Diagram.eval,number r h]
end Units

end Vive.Core.Reference.Library.UTF16
