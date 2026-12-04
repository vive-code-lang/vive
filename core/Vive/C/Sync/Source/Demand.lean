-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Recipe
import Vive.Core.Reference.Interleaving.Segments.Script
import Vive.Core.Reference.Interleaving.Segments.Fork
import Vive.Core.Reference.Library.Adapter.Structure

/-! Interpret the source-side handshake through the same symbolic requests as the generated C worker. Typed slots can contain nested records and references. The external provider sees words, and its outgoing status and stages agree with the recipe’s raw note. -/
namespace Vive.C.Sync.Source

open Callback.Workers (Term)
open Native (Recipe Keys)
open Core.Reference (Memory Value)
open Core.Reference.Library.Adapter (Payload)
open Core.Reference.Library Core.Reference.Interleaving
abbrev Obj := Payload Term Empty
abbrev Field := Adapter.Symbol Term Obj
abbrev Frame := Adapter.Template Term Obj
abbrev Demand := Segments.Request Term Obj
abbrev Head (p : Core.Checked) := Segments.Head p Term Obj
abbrev Cursor (p : Core.Checked) := Segments.Cursor p Term Obj

structure Input where
  keys : Keys
  policy : Core.RunPolicy
  memory : Memory

def input (x : Input) : Adapter.Env Term Empty := ⟨x.keys.env.eval,Empty.elim,x.policy,fun _ => x.memory,0,#[]⟩
def env (x : Input) := (input x).structured
def reader (p : Core.Checked) : Adapter.Reader env p := {primitive := Adapter.structured? input}

def field : Term → Field
  | .word w => .word (.lit w)
  | t => .word (.ref t)

theorem scalar (x : Input) (t : Term) : (env x).value (field t) = some (.word (x.keys.env.eval t)) := by cases t <;> rfl

def converted : Callback.Workers.Cell Term Nat → Field
  | .word w => field w
  | _ => .vacant

def fields (v : List (Callback.Workers.Cell Term Nat)) : Frame := (v.map converted).toArray

def demand (r : Recipe) : Demand :=
  ⟨r.leaf.symbol, fields r.leaf.slots,r.ok,fields r.leaf.returned.slots⟩

def demands (rs : List Recipe) := rs.map demand

private theorem unfoldFields (x : Input) (v : List (Callback.Workers.Cell Term Nat)) :
    (env x).slots (fields v) = Workers.unpack (x.keys.env.map.slots v) := by
  simp only [Adapter.Env.slots,fields,Workers.unpack,Callback.Workers.Map.slots]
  simp only [List.map_toArray,List.map_map]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro cell _
  cases cell <;> first | rfl | exact scalar _ _

private theorem invert (q : Atomic.Request) (n : Option UInt64) : Workers.unpack (Workers.pack (q.raw n)) = q.raw n := by
  cases q <;> cases n <;> rfl

theorem args (x : Input) (r : Recipe) : (env x).slots (demand r).input = (r.note x.keys).call.args := by
  simp only [demand,unfoldFields,r.inputs,Atomic.Request.args,invert]

theorem offered (x : Input) (r : Recipe) :
    (env x).slots (demand r).out = (r.note x.keys).call.raw (r.note x.keys).reply.output := by
  simp only [demand,unfoldFields,r.outputs,invert]

theorem symbol (r : Recipe) : (demand r).symbol = (r.note x).call.op.symbol := by rw [r.primitive]; rfl

end Vive.C.Sync.Source
