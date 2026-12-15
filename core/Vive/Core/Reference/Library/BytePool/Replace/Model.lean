-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Model
import Vive.Core.Reference.Library.MapProbe.Borrow
import Vive.Core.Compaction.Replace

namespace Vive.Core.Reference.Library.BytePool.Replace
open Machine Adapter
open Vive.Core.Compaction.Replace (taken kept)

structure Input extends Request where
  value : Value
  fits : pool.entries.size<UInt64.size

namespace Input
variable (x : Input)
def row := x.toRequest.row
def cells := x.pool.entries.map Entry.record
def found := x.row.isSome
def old := x.row.getD ⟨0,0,.word 0⟩
def updated := {x.old with payload:=x.value}
def result := {x.pool with entries:=x.pool.entries.setIfInBounds x.id.toNat x.updated}
def args := #[some x.pool.record,word x.id,some x.value]
def after := release x.old.payload x.mem
def spec : Call :=
  if x.found then ⟨x.args,x.mem,x.policy,0,true,#[some x.result.record,word x.id,none],x.after⟩
  else ⟨x.args,x.mem,x.policy,0,false,x.args,x.mem⟩

theorem hit (h : x.found) : x.row=some x.old := by
  unfold found old at *;cases q:x.row <;>simp_all
theorem at_ (h : x.found) : x.cells[x.id.toNat]?=some x.old.record := by
  rw [cells,Array.getElem?_map,show x.pool.entries[x.id.toNat]?=some x.old from x.hit h];rfl
theorem below (h : x.found) : x.id.toNat<x.cells.size := (Array.getElem?_eq_some_iff.mp (x.at_ h)).1
theorem guard_ : decide (x.id < x.pool.entries.size.toUInt64) = x.found := by
  unfold found row Request.row
  simp only [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' x.fits]
  by_cases h : x.id.toNat < x.pool.entries.size
  · simp [h]
  · simp [h,Array.getElem?_eq_none (by omega : x.pool.entries.size ≤ x.id.toNat)]

end Input

inductive Mark where | id | delta | count | start | size deriving DecidableEq
inductive Data where | index | arena | rows | payload | proposal | opened | taken | kept | updated deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
structure Site (found : Bool) where
  val : Input
  property : val.found=found
  delta : UInt64 := 0

def site (s : Sample Input.found b) : Site b := {val:=s.val,property:=s.property}

abbrev Frame := Template Mark Part

def env (b : Bool) (s : Site b) : Env Mark Data :=
  let x := s.val
  {scalar
    | .id => x.id
    | .delta => s.delta
    | .count => x.pool.entries.size.toUInt64
    | .start => x.old.start
    | .size => x.old.size
   object
    | .index => x.index
    | .arena => x.pool.data
    | .rows => x.pool.rows
    | .payload => x.old.payload
    | .proposal => x.value
    | .opened => .compact x.pool.rowCap (.startAt x.cells x.id.toNat)
    | .taken => .compact x.pool.rowCap (taken x.cells x.id.toNat)
    | .kept => .compact x.pool.rowCap (kept x.cells x.id.toNat x.updated.record)
    | .updated => x.result.rows
   policy:=x.policy, memory:=fun m => if m=0 then x.mem else x.after,units:=0}

abbrev world (b : Bool) := World.structured (env b)
def item (v : Data) : Part := .tuple [.word (.ref .start),.word (.ref .size),.atom v]
def atom (v : Data) : Slot := .object (.atom v)
def pool (v : Data) : Slot := .object (.tuple [.atom .arena,.atom v])
def pattern (b : Bool) : Pattern Mark Part :=
  let args := #[pool .rows,.word (.ref .id),atom .proposal]
  if b then ⟨args,true,#[pool .updated,.word (.ref .id),.vacant],1⟩
  else ⟨args,false,args,0⟩

theorem meaning (b : Bool) (s : Site b) : (pattern b).eval (world b s)=s.val.spec := by
  unfold Input.spec;rw [s.property];cases b <;>rfl

end Vive.Core.Reference.Library.BytePool.Replace
