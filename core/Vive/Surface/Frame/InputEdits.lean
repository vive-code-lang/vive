-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope
import Vive.Surface.Frame.Operands

namespace Vive.Surface.Frame

def Callables.abstractInput (s : Callables) (ty : String) : Bool :=
  !s.parameters.isEmpty && (s.parameters.contains ty ||
    (ty.endsWith ">" && s.storageType? ty matches some (.var _)))

/-- An abstract value may be an owner. Snapshot it only across an edit
    to its own place, so unrelated effects never require a copy. -/
abbrev InputEdits := Std.HashMap String Nat

namespace InputEdits

private def place? (path : String → String) (e : Expr) : Option String := do
  let (.name t,fields) := fieldPath e | none
  return path (".".intercalate (t.text :: fields))

def targets (path : String → String) (c : Callable) (args : List Expr)
    (captures : List (String × CallMode)) : List String := Id.run do
  let mut out := []
  for (f,arg) in c.inputs.zip args do
    if c.mode f matches .edit | .take | .frame then
      let place := match arg with
        | .unary t e => if t.text == "edit" || t.text == "move" then e else arg
        | _ => arg
      if let some n := place? path place then out := n :: out
  for (n,mode) in captures do
    if mode matches .edit | .take | .frame then out := n :: out
  return out

private def visit {m} [Monad m] (path : String → String) (call : Token → Array Expr → m (List String))
    (index : Nat) (edits : InputEdits) (e : Expr) : m InputEdits := do
  match e with
  | .call t args =>
    let mut out := (← call t args).foldl (fun acc n => acc.insert n index) edits
    for arg in args.attach do out ← visit path call index out arg.val
    return out
  | .unary t a =>
    let out := if t.text == "move" then (place? path a).elim edits (fun n => edits.insert n index) else edits
    visit path call index out a
  | .propagate _ a | .field a _ => visit path call index edits a
  | .index a _ b | .binary _ a b => visit path call index (← visit path call index edits a) b
  | .window a _ b c => visit path call index (← visit path call index (← visit path call index edits a) b) c
  | _ => pure edits
termination_by sizeOf e
decreasing_by all_goals first | (have := Array.sizeOf_lt_of_mem arg.property; simp_wf; omega) | (simp_wf; omega)

/-- Resolve hidden and forwarded operands in a nested call. The outer
    call's own edits and transfers happen at dispatch. -/
def collect {m} [Monad m] (path : String → String) (call : Token → Array Expr → m (List String))
    (args : Array Expr) : m InputEdits := do
  let mut edits : InputEdits := {}
  for i in [1:args.size] do
    let arg := args[i]!
    let e := match arg with
      | .unary t a => if t.text == "move" then a else arg
      | _ => arg
    edits ← visit path call i edits e
  return edits

end InputEdits
end Vive.Surface.Frame
