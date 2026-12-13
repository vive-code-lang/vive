-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetScan.Model
import Vive.Core.Reference.Library.Sparse.Row

/-! Consuming iteration owns a row with a cleared prefix. A drain
    also retains the directory, mask and original resident count. -/
namespace Vive.Core.Reference.Library.SetInto
open Adapter
structure Request where
  past : Nat
  rest : Sparse.Row
  fits : past+rest.length < UInt64.size
  dir : Value
  mask : UInt64
  top : UInt64
  free : UInt64
  initial : UInt64
  policy : RunPolicy
  mem : Memory
def Request.row (x : Request) := Sparse.entry x.past x.rest
def Request.len (x : Request) := Sparse.count x.rest
def Request.hit (x : Request) := SetScan.first x.rest
def Request.live (x : Request) := x.hit.2.isSome
def Request.item (x : Request) := x.hit.2.getD (.word 0)
def Request.gap (x : Request) := x.hit.1-1
def Request.units (x : Request) := if x.live then x.hit.1 else 0
def Request.token (x : Request) := Value.record [x.row,.word x.past.toUInt64]
def Request.drain (x : Request) := Value.record [x.token,x.dir,.word x.mask,.word x.initial]
def Request.owner (x : Request) := Value.record [Sparse.entry 0 x.rest,x.dir,.word x.mask,.word x.top,.word x.free]
def Request.init (x : Request) : Request :=
  {x with past:=0,initial:=x.len.toUInt64,fits:=by have:=x.fits;omega}
def Request.advance (x : Request) : Request :=
  {x with past:=x.past+x.hit.1,rest:=x.rest.drop x.hit.1,
          fits:=by have b := SetScan.bounded x.rest;have:=x.fits;simp only [hit,List.length_drop];omega}
def Request.release (x : Request) := {x.mem with held:=x.mem.held-(x.past+x.rest.length)}
theorem Request.len_fit (x : Request) : x.len<UInt64.size := by
  have h:=x.fits;have:=Sparse.width x.rest;unfold len;omega
theorem Request.present (x : Request) : x.live=decide (x.len≠0) := by
  unfold live hit len Sparse.count Sparse.items; rw [SetScan.resident]; cases x.rest.filterMap id <;> simp
theorem Request.vacant (x : Request) (h : x.live=false) : x.len=0 := by
  have := of_decide_eq_false (x.present.symm.trans h);omega
theorem Request.exhaustion (x : Request) : (x.len.toUInt64==0) = !x.live := by
  rw [x.present]
  by_cases z : x.len=0 <;> simp [z,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.len_fit]

private theorem padded (i : Nat) (k : Value) (xs : Sparse.Row) :
    SetScan.first (Sparse.pad i (some k::xs))=(i+1,some k) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show Sparse.pad (i+1) (some k::xs)=none::Sparse.pad i (some k::xs) by
      simp [Sparse.pad,List.replicate_succ]]
    simp [SetScan.first,ih]
theorem Request.pieces (x : Request) (h : x.live) :
    x.rest=Sparse.pad x.gap (some x.item :: x.advance.rest) ∧ x.hit.1=x.gap+1 := by
  have nz : x.len≠0 := of_decide_eq_true (x.present.symm.trans h)
  obtain ⟨n,v,ys,eq⟩ := Sparse.found (Nat.pos_of_ne_zero nz)
  have value : x.hit=(n+1,some v) := by unfold hit;rw [eq,padded]
  have tail : x.advance.rest=ys := by
    change x.rest.drop x.hit.1 = ys
    rw [value,eq]
    simpa [Sparse.pad] using List.drop_append (l₁:=List.replicate n none) (l₂:=some v::ys) 1
  simp [tail,gap,item,value,eq]
theorem Request.suffix (x : Request) (h : x.live) :
    Sparse.items x.rest=x.item::Sparse.items x.advance.rest := by
  rw [(x.pieces h).1,Sparse.padded,Sparse.occupied]
theorem Request.step (x : Request) (h : x.live) : x.len=x.advance.len+1 := by
  unfold len Sparse.count; rw [x.suffix h];rfl

inductive Query where
  | setLen | capacity | isEmpty | dropSet
  | start | next | len | empty | drain | drainNext | drainLen
def spec (kind : Query) (x : Request) : Call :=
  let advance (v : Request → Value) : Call :=
    let args := #[some (v x),none]
    ⟨args,x.mem,x.policy,x.units,x.live,
      if x.live then #[some (v x.advance),some x.item] else args,x.mem⟩
  let read (v : Value) (n : UInt64) : Call :=
    let src := some v.reference
    ⟨#[src,none],x.mem,x.policy,x.units,true,#[src,some (.word n)],x.mem⟩
  let length (v : Value) := read v x.len.toUInt64
  let open_ (v : Value) (m : Memory) : Call :=
    ⟨#[some x.owner,none],x.mem,x.policy,x.units,true,#[none,some v],m⟩
  match kind with
  | .setLen => length x.owner
  | .capacity => read x.owner x.rest.length.toUInt64
  | .isEmpty => read x.owner (if x.live then 0 else 1)
  | .dropSet => ⟨#[some x.owner],x.mem,x.policy,x.units,true,#[none],Reference.release x.owner x.mem⟩
  | .start => open_ x.init.token (Reference.release x.dir x.mem)
  | .next => advance Request.token
  | .len => length x.token
  | .empty =>
    let args := #[some x.token]
    ⟨args,x.mem,x.policy,x.units,!x.live,if x.live then args else #[none],if x.live then x.mem else x.release⟩
  | .drain => open_ x.init.drain x.mem
  | .drainNext => advance Request.drain
  | .drainLen => length x.drain
end Vive.Core.Reference.Library.SetInto
