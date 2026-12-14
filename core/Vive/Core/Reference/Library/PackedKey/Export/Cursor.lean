-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Export.Field
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Adapter.Formula.Reader
import Vive.Core.Reference.Library.Adapter.Structure

namespace Vive.Core.Reference.Library.PackedKey.Export
open Adapter

structure Cursor where
  x : Request
  i : Nat
  start : Bool
  saved : Slots
  bound : i≤x.groups
  initial : start=true → i=0
  go : start=false → x.valid
def first (x : Request) : Cursor := ⟨x,0,true,#[],Nat.zero_le _,fun _ => rfl,by simp⟩
def next (c : Cursor) (s : Slots) (ok : c.x.valid) (j : Nat) (le : j≤c.x.groups) : Cursor :=
  ⟨c.x,j,false,s,le,by simp,fun _=>ok⟩

inductive Phase where | enter (size room : Bool) | full | tail (width : Fin 8)
  deriving DecidableEq
def route (c : Cursor) :=
  if c.start then Phase.enter (decide (c.x.n≤c.x.k.size.toNat)) (decide c.x.room)
  else if c.i<c.x.groups then .full else .tail ⟨c.x.tail,Nat.mod_lt _ (by decide)⟩
abbrev Given := Sample route
def node (c : Cursor) : Sigma Given := ⟨route c,⟨c,rfl⟩⟩

theorem entry (r : Given (.enter sz room)) :
    r.val.start=true ∧ decide (r.val.x.n≤r.val.x.k.size.toNat)=sz ∧ decide r.val.x.room=room := by
  have h:=r.property;unfold route at h
  by_cases b : r.val.start
  · simp only [b,↓reduceIte,Phase.enter.injEq] at h;exact ⟨b,h⟩
  · rw [if_neg b] at h;split at h <;>contradiction
theorem full (r : Given .full) : r.val.start=false ∧ r.val.i<r.val.x.groups := by
  have h:=r.property;unfold route at h
  by_cases b : r.val.start
  · rw [if_pos b] at h;contradiction
  · have no : r.val.start=false := by cases v : r.val.start <;>simp_all
    rw [if_neg b] at h
    split at h
    · exact ⟨no,by assumption⟩
    · contradiction
theorem last (r : Given (.tail n)) : r.val.start=false ∧ r.val.i=r.val.x.groups ∧ r.val.x.tail=n.val := by
  have h:=r.property;unfold route at h
  by_cases b : r.val.start
  · rw [if_pos b] at h;contradiction
  · have no : r.val.start=false := by cases v : r.val.start <;>simp_all
    rw [if_neg b] at h
    split at h
    · contradiction
    · exact ⟨no,by have:=r.val.bound;omega,congrArg Fin.val (Phase.tail.inj h)⟩

inductive Arg where | size | offset | count | pos | packet deriving DecidableEq
inductive Store where | owner | dst | target deriving DecidableEq
abbrev F := Formula Arg
abbrev Part := Payload F Store
def size : F := .var .size
def offset : F := .var .offset
def n : F := .var .count
def i : F := .var .pos
def packet : F := .var .packet
def groups := n >>> 3

def source (c : Cursor) : Env Arg Store where
  scalar
    | .size => c.x.k.size | .offset => c.x.offset | .count => c.x.count
    | .pos => c.i.toUInt64 | .packet => c.x.k.data.cells[c.i]!
  object
    | .owner => c.x.k.data.owner | .dst => .byteView c.x.dst | .target => .byteView c.x.target
  memory m := c.x.after (8*c.i+m)
  policy := c.x.policy
  saved := c.saved
def symbols (c : Cursor) := Formula.adapt (source c)
def env (c : Cursor) : Env Arg Part := {source c with object:=(symbols c).structured.object}
abbrev values (c : Cursor) := Formula.adapt (env c)
abbrev world (s : Phase) := fun r : Given s => values r.val
def eval (c : Cursor) (u : F) := u.eval (source c).scalar

theorem count (c : Cursor) : eval c groups=c.x.groups.toUInt64 := by
  change (c.x.count >>> 3)=(c.x.count.toNat/8).toUInt64
  simpa using Extent.groups _ c.x.count.toNat_lt
theorem small (c : Cursor) : c.x.groups<2^61 := by
  have:=c.x.count.toNat_lt;unfold Request.groups Request.n;omega
def width : Phase → Nat | .enter ..=>0 | .full=>8 | .tail t=>t.val
theorem enough (r : Given s) (plus : 0<width s) :
    r.val.x.valid ∧ 8*r.val.i+width s≤r.val.x.n := by
  cases s with
  | enter=>contradiction
  | full=>
    obtain ⟨go,lt⟩ := full r
    exact ⟨r.val.go go,by unfold Request.groups at lt;change _+8≤_;omega⟩
  | tail t=>
    obtain ⟨go,eq,nz⟩ := last r
    exact ⟨r.val.go go,by change 8*r.val.i+t.val≤_;rw [eq,←nz];unfold Request.groups Request.tail;omega⟩
end Vive.Core.Reference.Library.PackedKey.Export
