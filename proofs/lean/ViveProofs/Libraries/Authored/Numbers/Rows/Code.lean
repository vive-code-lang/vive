-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Model

/-! The selected workers use the same shape, with the
    physical layout and shift chosen by precision. A checked
    scalar worker supplies the numerical result at each index. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers.Rows
open Reference Reference.Library

open Format
def val (n : Nat) := word n.toUInt64
def mask (n : Nat) := n.toUInt64 &&& 3
def scale (i : Nat) (big : Bool) : Op := .bin .shl i (.reg 10) (.lit (shift big))
def checks (f : Format) (err : Nat) : List Instr := [
  .step (.len 3 f.big) 1 1,.step (.bin .shr 2 (.reg 3) (.lit 2)) 2 2,.step (.len 4 f.big) 3 3,
  .step (.bin .band 5 (.reg 4) (.lit 3)) 4 4,.step (.cmp .eq (.reg 5) (.lit 0)) 5 err,
  .step (.len 6 f.little) 6 6,.step (.bin .shl 7 (.reg 2) (.lit 1)) 7 7,.step (.cmp .eq (.reg 6) (.reg 7)) 8 err]
def code (f : Format) (name : String) : List Instr := checks f 22 ++ [
  .step (.set 8 (.reg 2)) 9 9,.step (.set 10 (.lit 0)) 10 10,.step (.cmp .lt (.reg 10) (.reg 2)) 11 21,
  .step (.set 9 (.reg 10)) 12 12,.step (scale 12 (!f.small)) 13 13,.step (.byteLoad 11 1 (.reg 12) f.read) 14 22,
  .step (.call name [] [11,14] []) 15 22,.step (.set 13 (.reg 14)) 16 16,.step (.clear 14) 17 17,
  .step (scale 15 f.small) 18 18,.step (.byteStore 0 (.reg 15) (.reg 13) f.write) 19 22,
  .step (.bin .add 10 (.reg 10) (.lit 1)) 20 20,.jump 10,.ret true,.ret false]
structure Reader (f : Format) (p : Checked) (q : CheckedProc) where
  scalar : Reference.Library.Worker p (Adapter.Implementation f.scalar p)
  body : Body q (code f scalar.name) 14
structure Scratch where
  pos : Option Value := none
  bits : Option Value := none
  off : Option Value := none
  value : Option Value := none
  dest : Option Value := none
  deriving Inhabited
namespace Windows
variable (r : Windows) (f : Format)
def w := val (r.wide f)
def s := val (r.half f)
def n := val (r.count f)
def two := val (r.count f*2)
def rem := word (mask (r.wide f))
def local_ (n w z m half target count : Option Value) (i : Option Value := none) (t : Scratch := {}) (temp : Option Value := none) :=
  #[Bytes.view r.dst,Bytes.view r.src,n,w,z,m,half,target,count,t.pos,i,t.bits,t.off,t.value,temp,t.dest]
def form (i : Nat) (scratch : Scratch) (temp : Option Value := none) :=
  r.local_ (r.n f) (r.w f) (r.w f) (r.rem f) (r.s f) (r.two f) (r.n f) (val i) scratch temp
def srcIndex (i : Nat) := val (i*f.input)
def dstIndex (i : Nat) := val (i*f.output)
def read (i : Nat) := word (r.number f i)
def wrote (i : Nat) := word (r.convert f i)
def done (i : Nat) : Scratch := ⟨val i,r.read f i,srcIndex f i,r.wrote f i,dstIndex f i⟩
def pos (i : Nat) (t : Scratch) := r.form f i {t with pos:=val i}
def offset (i : Nat) (t : Scratch) := r.form f i {t with pos:=val i,off:=srcIndex f i}
def got (i : Nat) (t : Scratch) (temp : Option Value) :=
  r.form f i {r.done f i with value:=t.value,dest:=t.dest} temp
def copied (i : Nat) (t : Scratch) (temp : Option Value) :=
  r.form f i {r.done f i with dest:=t.dest} temp
def stored (i : Nat) := r.form f i (r.done f i)
def call (i : Nat) := Request.mk (r.number f i) r.policy (r.image f i)
end Windows
theorem binary {fn : IR.Bin} (eq : fn.eval x y = z)
    (a : readArg s lhs = .ok x) (b : readArg s rhs = .ok y) :
    runOp pol s mem (.bin fn dst lhs rhs) = .ok ⟨true,s.set! dst (word z),mem⟩ := by
  simp only [runOp,a,b,eq,bind,Except.bind,pure,Except.pure]

theorem scaled (big : Bool) (h : i<2^64) :
    IR.Bin.shl.eval i.toUInt64 (shift big)=(i*bytes big).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [IR.Bin.eval,UInt64.toNat_shiftLeft,UInt64.toNat_ofNat_of_lt' h,Nat.shiftLeft_eq,UInt64.toNat_ofNat']
  cases big <;> rfl
theorem count (h : n<2^64) : IR.Bin.shr.eval n.toUInt64 2=(n/4).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [IR.Bin.eval,UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' h,Nat.shiftRight_eq_div_pow,UInt64.toNat_ofNat_of_lt' (by omega : n/4<2^64)]
  rfl
theorem partial_ (h : n<2^64) : (mask n==0)=decide (n%4=0) := by
  have eq : (mask n).toNat=n%4 := by
    rw [mask,UInt64.toNat_and,UInt64.toNat_ofNat_of_lt' h,show (3:UInt64).toNat=2^2-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  apply Bool.eq_iff_iff.mpr; simp [←UInt64.toNat_inj,eq]
theorem equal (h : a<2^64) (k : b<2^64) : (a.toUInt64==b.toUInt64)=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr; simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' h,UInt64.toNat_ofNat_of_lt' k]
end Numbers.Rows

end ViveProofs.Libraries.Authored
