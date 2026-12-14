-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Starts.Model
import Vive.Core.Reference.Library.PackedKey.Blend.Model
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Adapter.Structure

namespace Vive.Core.Reference.Library.PackedKey.Starts
open Adapter

structure Cursor where
  x : Input
  i : Nat
  begin_ : Bool
  saved : Slots
  bound : i≤x.count
  seen : x.prior (8*i)
  ok : begin_=false → x.fits
def first (x : Input) : Cursor := ⟨x,0,true,#[],Nat.zero_le _,by intro _ h;omega,by simp⟩
def start (c : Cursor) (s : Slots) (ok : c.x.fits) : Cursor :=
  {first c.x with saved:=s,begin_:=false,ok:=fun _ => ok}
def advanceTo (c : Cursor) (s : Slots) (ok : c.x.fits) (lt : c.i<c.x.count) (same : c.x.a c.i=c.x.b c.i) : Cursor :=
  ⟨c.x,c.i+1,false,s,lt,(c.x.packet c.seen).mpr same,fun _ => ok⟩

inductive Arg where | begin_ | size (which : Bool) | index | packet (which : Bool) deriving DecidableEq
abbrev F := Formula Arg
abbrev Part := Payload F Bool
def n : F := .var (.size true)
def i : F := .var .index
def a : F := .var (.packet false)
def b : F := .var (.packet true)
def count := n >>> 3
def rem := n &&& 7
def shift := Formula.binary .mul (8-rem) 8
def diff := (a ^^^ b) >>> shift
def Input.atKey (x : Input) (k : Bool) := if k then x.needle else x.key

def source (c : Cursor) : Env Arg Bool where
  scalar
    | .begin_ => if c.begin_ then 1 else 0
    | .size k => (c.x.atKey k).size
    | .index => c.i.toUInt64
    | .packet k => (c.x.atKey k).data.cells[c.i]!
  object k := (c.x.atKey k).data.owner
  memory _ := c.x.mem
  policy := c.x.policy
  saved := c.saved

def symbols (c : Cursor) := Formula.adapt (source c)
def env (c : Cursor) : Env Arg Part := {source c with object:=(symbols c).structured.object}
def eval (c : Cursor) (u : F) := u.eval (source c).scalar

theorem groups (c : Cursor) : eval c count=c.x.count.toUInt64 := by
  change (c.x.needle.size >>> 3)=(c.x.needle.size.toNat/8).toUInt64
  simpa using Extent.groups _ c.x.needle.size.toNat_lt
theorem rest (c : Cursor) : eval c rem=c.x.rem.toUInt64 := by
  change (c.x.needle.size &&& 7)=(c.x.needle.size.toNat%8).toUInt64
  simpa using Extent.tailSize _ c.x.needle.size.toNat_lt

theorem fragment (c : Cursor) (nz : c.x.rem≠0) : eval c diff=cut (c.x.a c.i) (c.x.b c.i) c.x.rem := by
  have lt : c.x.rem<8 := Nat.mod_lt _ (by decide)
  have amount : eval c shift=(Endian.bits (8-c.x.rem)).toUInt64 := by
    change (8-eval c rem)*8=_
    rw [rest,show 8-c.x.rem.toUInt64=(8-c.x.rem).toUInt64 from (UInt64.ofNat_sub (Nat.le_of_lt lt)).symm,Query.stride];rfl
  change _ >>> (eval c shift % 64)=_
  rw [amount,Blend.small (by omega)];rfl

inductive Phase where | open_ (ok : Bool) | test (same : Bool) | aligned | part (same : Bool)
  deriving DecidableEq
def tree : Formula.Tree Arg Phase :=
  .branch ⟨.eq,.var .begin_,1⟩
    (.branch ⟨.lt,.var (.size false),n⟩ (.leaf (.open_ false)) (.leaf (.open_ true)))
    (.branch ⟨.lt,i,count⟩ (.branch ⟨.eq,a,b⟩ (.leaf (.test true)) (.leaf (.test false)))
      (.branch ⟨.eq,rem,0⟩ (.leaf .aligned)
        (.branch ⟨.eq,diff,0⟩ (.leaf (.part true)) (.leaf (.part false)))))
abbrev Given := Formula.Input env tree
abbrev world (s : tree.Leaf) := Formula.world env tree s

def route (c : Cursor) :=
  if c.begin_ then Phase.open_ (decide c.x.fits)
  else if c.i<c.x.count then .test (c.x.a c.i==c.x.b c.i)
  else if c.x.rem=0 then .aligned
  else .part (cut (c.x.a c.i) (c.x.b c.i) c.x.rem==0)

theorem pick (r : Given s) : s.out=route r.val := by
  let c := r.val
  have eq := Formula.chosen r
  change s.out=(if (if c.begin_ then 1 else 0 : UInt64)==1 then
    if decide (c.x.key.size<c.x.needle.size) then .open_ false else .open_ true
    else if decide (c.i.toUInt64<eval c count) then
      if c.x.a c.i==c.x.b c.i then .test true else .test false
    else if eval c rem==0 then .aligned else if eval c diff==0 then .part true else .part false) at eq
  have sm : c.x.count<2^64 := by unfold Input.count Input.n;have:=c.x.needle.size.toNat_lt;omega
  have md : c.x.rem<8 := Nat.mod_lt _ (by decide)
  change s.out=route c
  rw [eq,route,groups,rest]
  simp only [decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' sm,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt c.bound sm)]
  by_cases op : c.begin_
  · by_cases fit : c.x.fits
    · have le : ¬c.x.key.size.toNat<c.x.needle.size.toNat := Nat.not_lt_of_ge fit
      simp [op,fit,le]
    · have lt : c.x.key.size.toNat<c.x.needle.size.toNat := Nat.lt_of_not_ge fit
      simp [op,fit,lt]
  · simp only [op,Bool.false_eq_true,↓reduceIte]
    by_cases lt : c.i<c.x.count
    · cases h : (c.x.a c.i==c.x.b c.i) <;>simp [lt]
    · have z : (c.x.rem.toUInt64==0)=decide (c.x.rem=0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (show c.x.rem<2^64 by omega)]
        rfl
      rw [z]
      by_cases nz : c.x.rem=0
      · simp [lt,nz]
      · rw [fragment c nz]
        cases h : (cut (c.x.a c.i) (c.x.b c.i) c.x.rem==0) <;>simp [lt,nz]
end Vive.Core.Reference.Library.PackedKey.Starts
