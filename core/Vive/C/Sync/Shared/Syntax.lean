-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Order

/-! The shared cell is a reference count, a mutex and one resident descriptor. Its provider syntax records the reference-counter operands and memory orders, the choice of blocking or nonblocking acquisition and the placement of descriptor publication. -/
namespace Vive.C.Sync.Shared

inductive Op where
  | create | retain | release | close | lock | unlock
  deriving DecidableEq, Repr

def Op.symbol : Op → String
  | .create => "vv_shared_new"
  | .retain => "vv_shared_acquire"
  | .release => "vv_shared_release"
  | .close => "vv_shared_close"
  | .lock => "vv_shared_lock"
  | .unlock => "vv_shared_unlock"

def all : List Op := [.create,.retain,.release,.close,.lock,.unlock]

theorem complete (op : Op) : op ∈ all := by cases op <;> decide

def named (symbol : String) := all.find? (·.symbol == symbol)
@[simp] theorem named_symbol (op : Op) : named op.symbol = some op := by cases op <;> decide

inductive Code where
  | create (refs : UInt64)
  | retain (amount : UInt64) (order : Order)
  | release (amount : UInt64) (order : Order)
  | close (order : Order)
  | lock (wait nowait : Bool)
  | unlock
  deriving DecidableEq, Repr

def Op.expected : Op → Code
  | .create => .create 1
  | .retain => .retain 1 .relaxed
  | .release => .release 1 .release
  | .close => .close .acquire
  | .lock => .lock true false
  | .unlock => .unlock

structure Layout where
  object : String
  mutex : String
  count : String
  value : String
  address : String
  deriving DecidableEq, Repr

def Layout.parse (text : String) : Option Layout :=
  Source.declarations (fun ts => do
    let [.name "typedef",.name "struct",.symbol "{",.name "pthread_mutex_t",.name mutex,.symbol ";",
      .name "atomic_size_t",.name shares,.symbol ";",.name "vv_buffer",.name value,.symbol ";",
      .symbol "}",.name alias,.symbol ";"] := ts | none
    let ptr ← Source.pointer text alias
    guard (Sync.Parser.distinct [mutex,shares,value,alias,ptr])
    return ⟨alias,mutex,shares,value,ptr⟩) (text.splitOn "\n")

end Vive.C.Sync.Shared
