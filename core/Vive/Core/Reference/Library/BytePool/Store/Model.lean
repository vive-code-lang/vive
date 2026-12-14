-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Intern.Laws
import Vive.Core.Reference.Library.BytePool.Replace.Model

/-! Interning discards a duplicate proposal. Putting replaces the
    resident payload without changing its ordinal or spelling. -/
namespace Vive.Core.Reference.Library.BytePool.Store
open Index
abbrev Input := Intern.Input
inductive Kind where | pool | table | put deriving DecidableEq

def swap (x : Input) : Replace.Input :=
  ⟨⟨x.rows,packed x.table,x.ordinal,x.memory,x.r.policy⟩,x.value,(Pool.lengths x.validPool).1⟩
def rows (k : Kind) (x : Input) :=
  if k=.put ∧ x.found then (swap x).result else x.rows
def memory (k : Kind) (x : Input) :=
  if x.found then if k=.put then (swap x).after else release x.value x.memory else x.memory

def slots (k : Kind) (cached : Bool) (x : Input) (index : Value) (pool : Pool) (v id : Option Value) :=
  let owner := some (Value.record [index,pool.record])
  let head := if k=.pool then #[some index,some pool.record,Bytes.view x.r.view] else #[owner,Bytes.view x.r.view]
  let head := if cached then head.push (word x.toRequest.key.raw) else head
  let tail := head.push v
  if k=.put then tail else tail.push id

def spec (k : Kind) (cached : Bool) (x : Input) : Adapter.Call :=
  let args := slots k cached x (packed x.t) x.pool (some x.value) none
  let out := slots k cached x (packed x.table) (rows k x)
    (if x.ok then none else some x.value) (if x.ok then word x.ordinal else none)
  ⟨args,x.r.mem,x.r.policy,x.work cached,x.ok,out,memory k x⟩

theorem existing (x : Input) (hit : x.found) : x.toRequest.result=some x.ordinal := by
  unfold Intern.Input.ordinal;rw [if_pos hit]
  have live : x.toRequest.result.isSome:=hit
  change x.toRequest.result=some (x.toRequest.result.getD 0)
  cases h:x.toRequest.result <;>simp_all

theorem selected (x : Input) (hit : x.found) : (swap x).found := by
  obtain ⟨e,slot,good,_⟩ := x.toRequest.row (existing x hit)
  have after_ : x.rows.entries[x.ordinal.toNat]?=some e := (x.retains slot good).1
  change (x.rows.entries[x.ordinal.toNat]?).isSome
  rw [after_];rfl

theorem noMiss (x : Input) (hit : x.found) : x.ok := by simp [Intern.Input.ok,hit]

end Vive.Core.Reference.Library.BytePool.Store
