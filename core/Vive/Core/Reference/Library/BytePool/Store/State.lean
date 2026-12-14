-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Store.Laws

namespace Vive.Core.Reference.Library.BytePool.Store
open Adapter
abbrev Phase := Option Bool
def which (x : Input) : Phase := if x.ok then some x.found else none
abbrev State := Sample which
theorem takes (a : State s) : a.val.ok=s.isSome := by
  have h := congrArg Option.isSome a.property
  unfold which at h
  cases e:a.val.ok <;> simpa [e] using h
theorem hit (a : State s) : a.val.found=s.getD false := by
  have h := a.property
  unfold which at h
  by_cases found : a.val.found
  · rw [if_pos (noMiss _ found),found] at h
    rw [found,←h];rfl
  · have no := Bool.eq_false_iff.mpr found
    rw [no] at h ⊢
    split at h <;>rw [←h] <;>rfl

inductive Data where | index | rows | query | value | next | changed | edited deriving DecidableEq
abbrev Part := Payload Bool Data
abbrev Slot := Symbol Bool Part
abbrev Frame := Template Bool Part
def env (cached : Bool) (s : Phase) (a : State s) : Env Bool Data :=
  let x := a.val
  {scalar:=fun b=>if b then x.ordinal else x.toRequest.key.raw
   object
    | .index => Index.packed x.t
    | .rows => x.pool.record
    | .query => .byteView x.r.view
    | .value => x.value
    | .next => Index.packed x.table
    | .changed => x.rows.record
    | .edited => (swap x).result.record
   memory
    | 0 => x.r.mem
    | 1 => x.memory
    | 2 => (swap x).after
    | _ => release x.value x.memory
   units:=x.work cached,policy:=x.r.policy}

abbrev world (cached : Bool) (s : Phase) := World.structured (env cached s)
def atom (v : Data) : Slot := .object (.atom v)
def ord : Slot := .word (.ref true)
def head (k : Kind) (cached : Bool) (i r : Data) : Frame :=
  let own := if k=.pool then #[atom i,atom r] else #[.object (.tuple [.atom i,.atom r])]
  let args := own.push (atom .query)
  if cached then args.push (.word (.ref false)) else args

def state (k : Kind) (cached : Bool) (i r : Data) (v id : Slot) : Frame :=
  let args := (head k cached i r).push v
  if k=.put then args else args.push id

def pattern (k : Kind) (cached : Bool) (s : Phase) : Pattern Bool Part :=
  let found := s.getD false
  let edits := found && k==.put
  let out := state k cached .next (if edits then .edited else .changed)
    (if s.isSome then .vacant else atom .value) (if s.isSome then ord else .vacant)
  ⟨state k cached .index .rows (atom .value) .vacant,s.isSome,out,if edits then 2 else if found then 3 else 1⟩

theorem meaning (k : Kind) (cached : Bool) (s : Phase) (a : State s) :
    (pattern k cached s).eval (world cached s a)=spec k cached a.val := by
  unfold spec rows memory;rw [takes a,hit a]
  cases s
  · cases k <;>cases cached <;>rfl
  · rename_i b;cases b <;>cases k <;>cases cached <;>rfl

end Vive.Core.Reference.Library.BytePool.Store
