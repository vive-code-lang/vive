-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Shared.Syntax

/-! Read the actual descriptor transfers and their order relative to pthread operations. Allocation is checked for failure before initialization. Mutex initialization failure frees the same allocation. Close first tests the share count, then transfers the descriptor, destroys the mutex and frees the cell. Lock publishes after successful acquisition and unlock stores before releasing. -/
namespace Vive.C.Sync.Shared

namespace Parser
open Callback.Parser (Read expect name)
open Sync.Parser

private def valid (l : Layout) (locals : List String) := distinct (l.object :: l.address :: locals)

private def mutex (l : Layout) (p : String) := addr p l.mutex
private def cell (l : Layout) (p : String) := member p l.value

private def write (l : Layout) (p val : String) := expect (cell l p ++ "=" ++ val ++ ";")
private def load (l : Layout) (p out : String) := expect ("*" ++ out ++ "=" ++ cell l p ++ ";")
private def apply_ (l : Layout) (action p : String) := expect ("pthread_mutex_" ++ action ++ "(" ++ mutex l p ++ ");")

private def create (l : Layout) : Read Code := do
  let payload ← param ("bool " ++ Op.create.symbol ++ "(vv_buffer")
  let dest ← output
  body
  let p ← allocation l.object
  guard (valid l [payload,dest,p])
  expect ("if (pthread_mutex_init(" ++ mutex l p ++ ",NULL)) { free(" ++ p ++ "); return false; }")
  let n ← count p l.count
  write l p payload
  publish dest p
  return .create n

private def adjust_ (l : Layout) (which : Op) (prim : String) (code : UInt64 → Order → Code) : Read Code := do
  let id ← begin_ which.symbol
  body
  guard (valid l [id])
  let (o,n) ← adjust prim (heap l.address id) l.count
  expect ";"
  return code n o

private def dest := param ", vv_buffer *"
private def var (l : Layout) (id : String) (locals : List String) : Read String := do
  body
  let p ← local_ l.object l.address id
  guard (valid l (p::id::locals))
  return p

private def close (l : Layout) : Read Code := do
  let id ← begin_ Op.close.symbol
  let out ← dest
  let p ← var l id [out]
  expect "if ("
  let explicit_ ← builtin "atomic_load"
  expect (addr p l.count)
  let mode ← order explicit_
  expect ")) return false;"
  load l p out
  apply_ l "destroy" p
  expect ("free(" ++ p ++ ");")
  return .close mode

private def acquire (l : Layout) (p : String) : Read Bool := do
  let fn ← name
  expect ("(" ++ mutex l p ++ ")")
  if fn == "pthread_mutex_lock" then return true
  guard (fn == "pthread_mutex_trylock")
  return false

private def lock (l : Layout) : Read Code := do
  let id ← begin_ Op.lock.symbol
  let wait ← input
  let out ← dest
  let p ← var l id [wait,out]
  expect ("if (" ++ wait ++ "?")
  let yes ← acquire l p
  expect ":"
  let no ← acquire l p
  expect ") return false;"
  load l p out
  return .lock yes no

private def unlock (l : Layout) : Read Code := do
  let id ← begin_ Op.unlock.symbol
  let payload ← param ", vv_buffer"
  let p ← var l id [payload]
  write l p payload
  apply_ l "unlock" p
  return .unlock

def function_ (l : Layout) (op : Op) : Read Code := do
  let c ← match op with
    | .create => create l
    | .retain => adjust_ l .retain "add" .retain
    | .release => adjust_ l .release "sub" .release
    | .close => close l
    | .lock => lock l
    | .unlock => unlock l
  end_
  return c

end Parser

def parse (text : String) (op : Op) : Option Code := do
  let layout ← Layout.parse text
  let ts ← Source.body text op.symbol
  Callback.Parser.complete (Parser.function_ layout op) ts

def Checked (text : String) := ∀ op ∈ all, parse text op = some op.expected
instance : Decidable (Checked text) := by unfold Checked; infer_instance

theorem Checked.read (h : Checked text) (op : Op) : parse text op = some op.expected := h op (complete op)

end Vive.C.Sync.Shared
