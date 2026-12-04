-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source

/-! Memory orders cited by the parsed C11 operations. The public word accesses use the default sequentially consistent order. Reference counts use the explicit orders at their corresponding operations. -/
namespace Vive.C.Sync

inductive Order
  | relaxed | acquire | release | acqRel | seqCst
  deriving Repr, DecidableEq

def Order.parse : String → Option Order
  | "memory_order_relaxed" => some .relaxed
  | "memory_order_acquire" => some .acquire
  | "memory_order_release" => some .release
  | "memory_order_acq_rel" => some .acqRel
  | "memory_order_seq_cst" => some .seqCst
  | _ => none

def Order.acquires : Order → Bool | .acquire | .acqRel | .seqCst => true | _ => false
def Order.releases : Order → Bool | .release | .acqRel | .seqCst => true | _ => false

namespace Parser
open Callback.Parser (Read name expect accept number)

def distinct (names : List String) : Bool :=
  names.all (fun id => Scalar.Lexer.identifier id && !["uintptr_t","malloc","free"].contains id) && decide names.Nodup

def param (before : String) : Read String := do
  expect before
  name

def begin_ (sym : String) := param ("bool " ++ sym ++ "(uint64_t")
def input := param ", uint64_t"
def output := param ", uint64_t *"

def body : Read Unit := expect ") {"
def end_ : Read Unit := expect "return true; }"

def allocation (ty : String) : Read String := do
  let p ← param (ty ++ " *")
  expect ("= malloc(sizeof *" ++ p ++ "); if (!" ++ p ++ ") return false;")
  return p

def heap (fn id : String) := fn ++ "(" ++ id ++ ")"

def local_ (ty fn id : String) : Read String := do
  let p ← param (ty ++ " *")
  expect ("= " ++ heap fn id ++ ";")
  return p

def member (p key : String) := p ++ "->" ++ key
def addr (p key : String) := "&" ++ member p key
def publish (out p : String) : Read Unit := expect ("*" ++ out ++ " = (uint64_t)(uintptr_t)" ++ p ++ ";")

def count (p key : String) : Read UInt64 := do
  expect ("atomic_init(" ++ addr p key ++ ",")
  let n ← number
  expect ");"
  return n

def builtin (name : String) : Read Bool := do
  if ← accept (name ++ "(") then return false
  expect (name ++ "_explicit(")
  return true

def order (explicit_ : Bool) : Read Order := do
  if !explicit_ then return .seqCst
  expect ","
  liftM (Order.parse (← name))

def adjust (op p key : String) : Read (Order × UInt64) := do
  let explicit_ ← builtin ("atomic_fetch_" ++ op)
  expect (addr p key ++ ",")
  let n ← number
  let mode ← order explicit_
  expect ")"
  return (mode,n)

def right (name target : String) : Read Order := do
  let explicit_ ← builtin name
  expect target
  let mode ← order explicit_
  expect ");"
  return mode

end Parser

end Vive.C.Sync
