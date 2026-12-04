-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Order

/-! Syntax of the atomic-word provider. Reference updates record their explicit orders, operands and conditional final release. Value operations keep the primitive and its order, including both orders of a strong compare-and-exchange. -/
namespace Vive.C.Sync.Atomic

inductive Update
  | exchange | add | sub | and_ | or_ | xor_
  deriving Repr, DecidableEq

def Update.name : Update → String
  | .exchange => "exchange"
  | .add => "fetch_add"
  | .sub => "fetch_sub"
  | .and_ => "fetch_and"
  | .or_ => "fetch_or"
  | .xor_ => "fetch_xor"

def Update.apply : Update → UInt64 → UInt64 → UInt64
  | .exchange,_,x => x
  | .add,n,x => n+x
  | .sub,n,x => n-x
  | .and_,n,x => n &&& x
  | .or_,n,x => n ||| x
  | .xor_,n,x => n ^^^ x

inductive Op
  | create | clone | release | load | store | modify (f : Update) | compare
  deriving Repr, DecidableEq

def Op.suffix : Op → String
  | .create => "new"
  | .clone => "clone"
  | .release => "release"
  | .load => "load"
  | .store => "store"
  | .modify u => u.name
  | .compare => "compare_exchange"

def Op.symbol (op : Op) := "vv_atomic_" ++ op.suffix

def all : List Op := [.create,.clone,.release,.load,.store,.compare,
  .modify .exchange,.modify .add,.modify .sub,.modify .and_,.modify .or_,.modify .xor_]

theorem complete (op : Op) : op ∈ all := by
  cases op <;> try decide
  case modify f => cases f <;> decide

def named (sym : String) := all.find? (·.symbol == sym)

@[simp] theorem named_symbol (op : Op) : named op.symbol = some op := by
  cases op <;> try decide
  case modify f => cases f <;> decide

inductive Code
  | create (refs : UInt64)
  | clone (n : UInt64) (order : Order)
  | release (n final : UInt64) (order : Order)
  | load (order : Order)
  | store (order : Order)
  | modify (change : Update) (order : Order)
  | compare (success failure : Order)
  deriving Repr, DecidableEq

def Op.expected : Op → Code
  | .create => .create 1
  | .clone => .clone 1 .relaxed
  | .release => .release 1 1 .acqRel
  | .load => .load .seqCst
  | .store => .store .seqCst
  | .modify u => .modify u .seqCst
  | .compare => .compare .seqCst .seqCst

structure Layout where
  object : String
  count : String
  value : String
  address : String
  deriving Repr, DecidableEq

def Layout.parse (text : String) : Option Layout :=
  Source.declarations (fun ts => do
    let [.name "typedef",.name "struct",.symbol "{",.name "atomic_size_t",.name refs,.symbol ";",
      .name "_Atomic",.symbol "(",.name "uint64_t",.symbol ")",.name val,.symbol ";",.symbol "}",.name ty,.symbol ";"] := ts | none
    let ptr ← Source.pointer text ty
    guard (Sync.Parser.distinct [refs,val,ty,ptr])
    return ⟨ty,refs,val,ptr⟩) (text.splitOn "\n")

def Layout.field (l : Layout) (id : String) := Sync.Parser.addr (Sync.Parser.heap l.address id) l.value

end Vive.C.Sync.Atomic
