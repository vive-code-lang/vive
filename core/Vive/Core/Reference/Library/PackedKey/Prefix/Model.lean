-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Span.Read
import Vive.Core.Reference.Library.Adapter.Structure

namespace Vive.Core.Reference.Library.PackedKey.Prefix
open Bytes.Lanes Adapter

structure Input extends Element.Input where
  stop : UInt64
namespace Input
variable (x : Input)
def n := x.stop.toNat-x.i.toNat
def valid := x.i.toNat<x.stop.toNat ∧ x.stop.toNat≤x.k.size.toNat
instance : Decidable x.valid := inferInstanceAs (Decidable (_<_ ∧ _≤_))
def contents (j : Nat) := x.k.octet (x.i.toNat+j)
def value := buffer x.contents (min 8 x.n)
def args (v : Option Value) := #[some (ContentKey.view x.k),word x.i,word x.stop,v]
def spec : Call :=
  ⟨x.args none,x.mem,x.policy,0,decide x.valid,x.args (if x.valid then word x.value else none),x.mem⟩

theorem diff (h : x.valid) : (x.stop-x.i).toNat=x.n := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h.1))];rfl
def span (h : x.valid) : Span.Input :=
  ⟨x.toInput,x.stop-x.i,by rw [x.diff h];unfold n;have:=h.1;omega,
    by rw [x.diff h];unfold n;have:=h.1;have:=h.2;omega⟩
def raw := if h : x.valid then (x.span h).value else 0

theorem clipped (h : x.valid) : Span.trim x.raw x.n=x.value := by
  rw [raw,dif_pos h]
  have ok := (x.span h).block
  change Span.trim _ (x.stop-x.i).toNat = buffer x.contents (min 8 (x.stop-x.i).toNat) at ok
  rw [x.diff h] at ok
  exact ok
end Input

inductive Mark where | index | stop | size | raw deriving DecidableEq
abbrev F := Formula Mark
abbrev Part := Payload F Unit
def index : F := .var .index
def stop : F := .var .stop
def size : F := .var .size
def raw : F := .var .raw
def count := stop-index
def shift := Formula.binary .mul (8-count) 8
def result (short : Bool) := if short then (raw >>> shift) <<< shift else raw

def data (x : Input) : Env Mark Unit where
  scalar | .index => x.i | .stop => x.stop | .size => x.k.size | .raw => x.raw
  object _ := x.k.data.owner
  memory _ := x.mem
  policy := x.policy
def symbols (x : Input) := Formula.adapt (data x)
def values (x : Input) : Env Mark Part := {data x with object:=(symbols x).structured.object}
def eval (x : Input) (f : F) := f.eval (data x).scalar

def tree : Formula.Tree Mark (Option Bool) :=
  let no := Diagram.leaf none
  let yes := Diagram.branch ⟨.lt,count,8⟩ (.leaf (some true)) (.leaf (some false))
  .branch ⟨.lt,index,stop⟩ (.branch ⟨.le,stop,size⟩ yes no) no
abbrev Given := Formula.Input values tree
abbrev world (s : tree.Leaf) := Formula.world values tree s

theorem route (x : Given s) : s.out=(if x.val.valid then some (decide (x.val.n<8)) else none) := by
  have eq := Formula.chosen x
  change s.out=(if decide (x.val.i<x.val.stop) then if decide (x.val.stop≤x.val.k.size) then
    if decide (x.val.stop-x.val.i<8) then some true else some false else none else none) at eq
  simp only [decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] at eq
  by_cases h : x.val.valid
  · rw [eq,if_pos h.1,if_pos h.2,x.val.diff h,if_pos h]
    by_cases lt : x.val.n<8 <;>simp [lt]
  · rw [eq,if_neg h]
    unfold Input.valid at h
    by_cases lt : x.val.i.toNat<x.val.stop.toNat
    · rw [if_pos lt,if_neg (fun le => h ⟨lt,le⟩)]
    · rw [if_neg lt]

theorem ready (x : Given s) (h : s.out.isSome) : x.val.valid := by
  rw [route x] at h
  by_cases no : x.val.valid
  · exact no
  simp [no] at h

theorem read (x : Input) (ok : x.valid) :
    eval x (result (decide (x.n<8)))=x.value := by
  rw [←x.clipped ok,Span.trim,result]
  by_cases lt : x.n<8
  · have nz : 0<x.n := by unfold Input.n;have := ok.1;omega
    have k : eval x shift=(Endian.bits (8-x.n)).toUInt64 := by
      change (8-(x.stop-x.i))*8=_
      have d : x.stop-x.i=x.n.toUInt64 := by rw [←x.diff ok];exact UInt64.ofNat_toNat.symm
      rw [d,show 8-x.n.toUInt64=(8-x.n).toUInt64 from (UInt64.ofNat_sub (Nat.le_of_lt lt)).symm,Query.stride];rfl
    simp only [lt,decide_true,↓reduceIte]
    change (x.raw >>> (eval x shift % 64)) <<< (eval x shift % 64)=_
    rw [k,Blend.small (by omega)];rfl
  · simp only [lt,decide_false,Bool.false_eq_true,↓reduceIte];rfl
end Vive.Core.Reference.Library.PackedKey.Prefix
