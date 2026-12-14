-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Ascii.Group
import Vive.Core.Reference.Library.PackedKey.Blend.Model
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Adapter.Structure

namespace Vive.Core.Reference.Library.PackedKey.Ascii
open Adapter

structure Cursor where
  x : Input
  i : Nat
  begin_ : Bool
  saved : Slots
  before : x.first≤i
  seen : x.plain (8*i)
  go : begin_=false → x.valid ∧ i≤x.end_

def first (x : Input) : Cursor :=
  ⟨x,x.first,true,#[],Nat.le_refl _,by intro _ lo hi;unfold Input.first at hi;omega,by simp⟩
def start (c : Cursor) (s : Slots) (ok : c.x.valid) : Cursor :=
  {first c.x with begin_:=false,saved:=s,go:=fun _ => ⟨ok,by
    have:=ok.1;change c.x.first≤c.x.end_;unfold Input.first Input.end_ extent;omega⟩}
def advanceTo (c : Cursor) (s : Slots) (ok : c.x.valid) (n : Nat) (le : c.i+n≤c.x.end_)
    (clean : c.x.plain (8*(c.i+n))) : Cursor :=
  ⟨c.x,c.i+n,false,s,by have:=c.before;omega,clean,fun _ => ⟨ok,le⟩⟩

inductive Arg where | begin_ | size | lo | hi | pos | end_ | mask | packet (add : Nat)
  deriving DecidableEq
abbrev F := Formula Arg
abbrev Part := Payload F Unit
def size : F := .var .size
def lo : F := .var .lo
def hi : F := .var .hi
def i : F := .var .pos
def end_ : F := .var .end_
def current : F := .var .mask
def all : F := .lit high
def initial := all >>> Formula.binary .mul (lo &&& 7) 8
def packet (j : Nat) : F := .var (.packet j)
def bits := packet 0 &&& current
def bundle := (bits ||| packet 1 ||| packet 2 ||| packet 3) &&& all
def lane_ := (Formula.zeros .high bits) >>> 3
def cand := Formula.binary .mul 8 i + lane_
def step (j : Nat) := if j=0 then i else i+.lit j.toUInt64

def source (c : Cursor) : Env Arg Unit where
  scalar
    | .begin_ => if c.begin_ then 1 else 0
    | .size => c.x.k.size | .lo => c.x.i | .hi => c.x.limit
    | .pos => c.i.toUInt64 | .end_ => c.x.end_.toUInt64
    | .mask => mask (c.x.skip c.i)
    | .packet j => c.x.packet (c.i+j)
  object _ := c.x.k.data.owner
  memory _ := c.x.mem
  policy := c.x.policy
  saved := c.saved

def symbols (c : Cursor) := Formula.adapt (source c)
def env (c : Cursor) : Env Arg Part := {source c with object:=(symbols c).structured.object}
def eval (c : Cursor) (u : F) := u.eval (source c).scalar

theorem advance (c : Cursor) (n : Nat) : eval c (step n)=(c.i+n).toUInt64 := by
  cases n with
  | zero=>rfl
  | succ n=>exact (UInt64.ofNat_add ..).symm

theorem beginAt (c : Cursor) : eval c (lo >>> 3)=c.x.first.toUInt64 := by
  change (c.x.i >>> 3)=(c.x.i.toNat/8).toUInt64
  simpa using Extent.groups _ c.x.i.toNat_lt

theorem shifted (c : Cursor) : eval c initial=mask (c.x.skip c.x.first) := by
  rw [Input.skip,if_pos rfl]
  change high >>> ((((c.x.i &&& 7)*8)%64))=_
  have rem : c.x.i &&& 7=(c.x.lo%8).toUInt64 := by simpa [Input.lo] using Extent.tailSize _ c.x.i.toNat_lt
  rw [rem,Query.stride,show 8*(c.x.lo%8)=Endian.bits (c.x.lo%8) from rfl,Blend.small (by omega)]
  rfl

theorem position (c : Cursor) : eval c cand=(c.x.candidate c.i).toUInt64 := by
  let v := Vive.BitEnd.high.count (c.x.bits c.i)
  have whereEq : eval c lane_=(where_ (c.x.bits c.i)).toUInt64 := by
    change (v >>> 3)=(v.toNat/8).toUInt64
    simpa using Extent.groups _ v.toNat_lt
  change 8*c.i.toUInt64+eval c lane_=_
  rw [whereEq,Input.candidate,show 8*c.i.toUInt64=(8*c.i).toUInt64 from (UInt64.ofNat_mul 8 _).symm]
  exact (UInt64.ofNat_add ..).symm
end Vive.Core.Reference.Library.PackedKey.Ascii
