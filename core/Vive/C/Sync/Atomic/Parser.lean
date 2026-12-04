-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Syntax

/-! Parse each atomic-word operation including every pointer, field, order and publication operand. The compare-exchange body uses the strong primitive, passes the address of its expected-value local and publishes that same local afterwards. -/
namespace Vive.C.Sync.Atomic

namespace Parser
open Callback.Parser (Read name expect number)
open Sync.Parser

private def valid (l : Layout) (locals : List String) := distinct (l.object :: l.address :: locals)

private def fresh (l : Layout) (initial dest : String) : Read Code := do
  let p ← allocation l.object
  guard (valid l [initial,dest,p])
  let n ← count p l.count
  expect ("atomic_init(" ++ addr p l.value ++ "," ++ initial ++ ");")
  publish dest p
  return .create n

private def clone (l : Layout) (id : String) : Read Code := do
  guard (valid l [id])
  let (o,n) ← adjust "add" (heap l.address id) l.count
  expect ";"
  return .clone n o

private def release (l : Layout) (id : String) : Read Code := do
  let var ← local_ l.object l.address id
  guard (valid l [id,var])
  expect "if ("
  let (o,n) ← adjust "sub" var l.count
  expect "=="
  let threshold ← number
  expect (") free(" ++ var ++ ");")
  return .release n threshold o

private def compare (l : Layout) (id expected desired out : String) : Read Code := do
  guard (valid l [id,expected,desired,out])
  let explicit_ ← builtin "atomic_compare_exchange_strong"
  expect (l.field id ++ ",&" ++ expected ++ "," ++ desired)
  let success ← order explicit_
  let failure_ ← order explicit_
  expect ("); *" ++ out ++ " = " ++ expected ++ ";")
  return .compare success failure_

private def modify (l : Layout) (f : Update) (id operand old : String) : Read Code := do
  guard (valid l [id,operand,old])
  expect ("*" ++ old ++ " =")
  return .modify f (←right ("atomic_" ++ f.name) (l.field id ++ "," ++ operand))

private def instruction (l : Layout) (operand : String) : Op → Read Code
  | .create => do
    let dest ← output
    body
    fresh l operand dest
  | .clone => do body; clone l operand
  | .release => do body; release l operand
  | .load => do
    let dest ← output
    body
    guard (valid l [operand,dest])
    expect ("*" ++ dest ++ " =")
    return .load (← right "atomic_load" (l.field operand))
  | .store => do
    let next ← input
    body
    guard (valid l [operand,next])
    return .store (← right "atomic_store" (l.field operand ++ "," ++ next))
  | .modify op => do
    let val ← input
    let dst ← output
    body
    modify l op operand val dst
  | .compare => do
    let before ← input
    let after_ ← input
    let dest ← output
    body
    compare l operand before after_ dest

def function_ (l : Layout) (op : Op) : Read Code := do
  let initial ← begin_ op.symbol
  let c ← instruction l initial op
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

end Vive.C.Sync.Atomic
