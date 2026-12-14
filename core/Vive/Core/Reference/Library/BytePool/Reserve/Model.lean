-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Model
import Vive.Core.Reference.Library.Collection.Capacity.Model

namespace Vive.Core.Reference.Library.BytePool
open Collection.Capacity

def Pool.entries_ (s : Pool) : State := ⟨s.rowCap,s.entries.map Entry.record⟩
def Pool.bytes_ (s : Pool) : State := ⟨s.byteCap,s.bytes.map Value.octet⟩
def Pool.valid (s : Pool) := s.entries_.valid .vector ∧ s.bytes_.valid .vector

namespace Reserve
open Collection
abbrev mode := Capacity.Mode.reserve false
structure Input where
  pool : Pool
  valid : pool.valid
  count : UInt64
  size : UInt64
  policy : RunPolicy
  mem : Memory

namespace Input
variable (x : Input)
def first : Capacity.Request .vector := ⟨x.pool.entries_,x.valid.1,x.count,x.policy,x.mem⟩
def rows := Capacity.result x.first mode
def second : Capacity.Request .vector := ⟨x.pool.bytes_,x.valid.2,x.size,x.policy,x.rows.mem⟩
def arena := Capacity.result x.second mode
def ok := x.rows.ok && x.arena.ok
def result := {x.pool with rowCap:=x.rows.cap,byteCap:=if x.rows.ok then x.arena.cap else x.pool.byteCap}
def memory := if x.rows.ok then x.arena.mem else x.rows.mem
def slots (pool : Pool) := #[some pool.record,word x.count,word x.size]
def spec : Adapter.Call := ⟨x.slots x.pool,x.mem,x.policy,0,x.ok,x.slots x.result,x.memory⟩

theorem validResult : x.result.valid := by
  refine ⟨invariant x.first mode,?_⟩
  unfold result
  split
  · exact invariant x.second mode
  · exact x.valid.2

theorem room (h : x.ok) :
    x.pool.entries.size+x.count.toNat≤x.result.rowCap ∧ x.pool.bytes.size+x.size.toNat≤x.result.byteCap := by
  rw [ok,Bool.and_eq_true] at h
  obtain ⟨a,b⟩ := h
  have one := enough x.first false
  have two := enough x.second false
  rw [←(granted x.first a).1] at one
  rw [←(granted x.second b).1] at two
  change x.pool.entries_.len+x.count.toNat≤x.rows.cap at one
  change x.pool.bytes_.len+x.size.toNat≤x.arena.cap at two
  simp only [Pool.entries_,Pool.bytes_,State.len,Array.size_map] at one two
  unfold result
  rw [if_pos a];exact ⟨one,two⟩

end Input
end Reserve
end Vive.Core.Reference.Library.BytePool
