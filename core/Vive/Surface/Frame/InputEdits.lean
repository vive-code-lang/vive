-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope
import Vive.Surface.Frame.Operands

namespace Vive.Surface.Frame

def Callables.abstractInput (s : Callables) (ty : String) : Bool :=
  !s.parameters.isEmpty && (s.parameters.contains ty ||
    (ty.endsWith ">" && s.storageType? ty matches some (.var _)))

/-- An abstract value may be an owner. Snapshot it only across an edit
    to its own place, so unrelated effects never require a copy. -/
abbrev InputEdits := Std.HashMap (Option String) Nat

namespace InputEdits

/-- A hidden edit can select just one element or window. For aliasing
    with that selection, retain the name of its enclosing object. -/
private def owner? : Expr → Option Token
  | .name t => some t
  | .field x _ | .window x .. | .index x .. => owner? x
  | _ => none

private def place? (path : String → String) (e : Expr) : Option String :=
  match fieldPath e with
  | (.name t,fields) => some (path (".".intercalate (t.text :: fields)))
  | (base,_) => (owner? base).map fun t => path t.text

/-- A read input keeps its descriptor on both exits. An exclusive
    window still grants write access to its backing storage. -/
structure Backing where
  calls : Callables
  placeType? : String → Option String

private def Backing.writable (b : Backing) (params : List String) (decl? : Option String) : Bool :=
  match decl?.bind b.calls.storageType? with
  | none | some (.var _) => true
  | some (.named n _) => params.contains n
  | some ty => ty.isExclusiveView

def targets (backing? : Option Backing) (path : String → String) (c : Callable) (args : List Expr)
    (captures : List (String × CallMode)) : List (Option String) := Id.run do
  let mut out := []
  for (f,arg) in c.inputs.zip args do
    if (c.mode f matches .edit | .take | .frame) || backing?.any (·.writable c.typeParams f.type) then
      let place := match arg with
        | .unary t e => if t.text == "edit" || t.text == "move" then e else arg
        | _ => arg
      out := place? path place :: out
  for (n,mode) in captures do
    if (mode matches .edit | .take | .frame) || backing?.any (fun b => b.writable [] (b.placeType? n)) then
      out := some n :: out
  return out

/-- After local, receiver and declared calls have been ruled out, a
    numeric constructor affects only the operands the visitor walks. -/
def unresolved (shapes : RecordShapes) (t : Token) (args : Array Expr) : List (Option String) :=
  let cast := Id.run (shapes.numericConstructor? (fun _ => pure false) t.text true)
  if args.size == 1 && cast.isSome then [] else [none]

private def visit {m} [Monad m] (path : String → String) (call : Token → Array Expr → m (List (Option String)))
    (index : Nat) (edits : InputEdits) (e : Expr) : m InputEdits := do
  match e with
  | .call t args =>
    let mut out := (← call t args).foldl (fun acc n => acc.insert n index) edits
    for arg in args.attach do out ← visit path call index out arg.val
    return out
  | .unary t a =>
    let out := if t.text == "move" then edits.insert (place? path a) index else edits
    visit path call index out a
  | .propagate _ a | .field a _ => visit path call index edits a
  | .index a _ b | .binary _ a b => visit path call index (← visit path call index edits a) b
  | .window a _ b c => visit path call index (← visit path call index (← visit path call index edits a) b) c
  | _ => pure edits
termination_by sizeOf e
decreasing_by all_goals first | (have := Array.sizeOf_lt_of_mem arg.property; simp_wf; omega) | (simp_wf; omega)

/-- A distinct scalar slot is independent of the array. A borrowed
    alias can reach the same bytes under another root, so keep the
    snapshot unless the edited slot has independent value storage. -/
def affects {m} [Monad m] (path : String → String) (scalar : String → Bool)
    (call : Token → Array Expr → m (List (Option String))) (source index : Expr) : m Bool := do
  let some place := place? path source | return true
  let edits ← visit path call 0 {} index
  let root := (place.splitOn ".").head!
  return edits.toList.any fun (target,_) =>
    match target with
    | none => true
    | some place =>
      let key := (place.splitOn ".").head!
      key == root || !scalar key

/-- Resolve hidden and forwarded operands in a nested call. The outer
    call's own edits and transfers happen at dispatch. -/
def collect {m} [Monad m] (path : String → String) (call : Token → Array Expr → m (List (Option String)))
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
