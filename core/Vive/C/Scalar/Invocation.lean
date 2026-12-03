-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Function

/-!
# Calls between scalar workers

A direct call passes scalar values and addresses of scalar objects.
The callee has an independent local frame. A pointer parameter names
one object of the suspended caller. The profile permits no other
observer of those objects during the call, requires separate pointer
arguments, and excludes pointer escape. We represent each borrowed
cell in the callee frame for the duration of the call and restore it
to its address on either return.
-/
namespace Vive.C.Scalar

structure Actual where
  place : Place
  pointer : Bool
  deriving DecidableEq, Repr

structure Invocation where
  symbol : String
  args : List Actual
  yes : String
  no : String
  deriving DecidableEq, Repr

def Invocation.exit (site : Invocation) (ok : Bool) := if ok then site.yes else site.no

namespace Parser

private def actual (ts : Tokens) : Option (Actual × Tokens) := do
  let (pointer,rest) := match ts with
    | .symbol "&" :: rest => (true,rest)
    | ts => (false,ts)
  let (.outer p,tail) ← object {} rest | none
  return (⟨p,pointer⟩,tail)

private def actuals : Nat → Tokens → Option (List Actual × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (arg,tail) ← actual ts
    match tail with
    | .symbol ")" :: ts => return ([arg],ts)
    | .symbol "," :: ts =>
      let (args,rest) ← actuals n ts
      return (arg :: args,rest)
    | _ => none

private def direct : Tokens → Option (String × List Actual × Tokens)
  | .name symbol :: .symbol "(" :: ts => do
    guard (Lexer.identifier symbol)
    if let .symbol ")" :: rest := ts then return (symbol,[],rest)
    let (args,rest) ← actuals ts.length ts
    return (symbol,args,rest)
  | _ => none

def invocation : Tokens → Option (Invocation × Tokens)
  | .name "if" :: .symbol "(" :: ts => do
    let (sym,args,.symbol ")" :: rest) ← direct ts | none
    let (yes,rest) ← jump rest
    let (no,rest) ← jump rest
    return (⟨sym,args,yes,no⟩,rest)
  | ts => do
    let (sym,args,.symbol ";" :: rest) ← direct ts | none
    let (label,rest) ← jump rest
    return (⟨sym,args,label,label⟩,rest)

end Parser

/-- C evaluates a value argument and applies the parameter conversion.
    A pointer argument transfers an object with its existing contents.
    Passing its address does not read an uninitialized value. -/
def Actual.pass (arg : Actual) (formal : Variable) (addr : Address) (store : Store) : Option Cell := do
  guard (arg.pointer == formal.pointer)
  let cell ← store (addr arg.place)
  if arg.pointer then
    guard (cell.ty == formal.ty && cell.writable)
    return cell
  return ⟨formal.ty, some (formal.ty.convert (← cell.contents)),true⟩

def Invocation.transferred (call : Invocation) (formals : List Variable) (addr : Address) (store : Store) : Store :=
  fun i => do (← call.args[i]?).pass (← formals[i]?) addr store

def Invocation.separate (call : Invocation) (addr : Address) :=
  ((call.args.filter (·.pointer)).map (addr ·.place)).Nodup

instance (call : Invocation) (addr : Address) : Decidable (call.separate addr) :=
  inferInstanceAs (Decidable (List.Nodup _))

def Invocation.enter (call : Invocation) (formals : List Variable) (fresh : Store)
    (addr : Address) (store : Store) : Option Store :=
  let passed := call.transferred formals addr store
  if call.separate addr ∧ call.args.length = formals.length ∧ ∀ i ∈ List.range formals.length, (passed i).isSome then
    some (fun i => if i < formals.length then passed i else fresh i)
  else none

def Invocation.referent (call : Invocation) (addr : Address) (cell : Nat) : Option Nat :=
  call.args.findIdx? fun arg => arg.pointer && addr arg.place == cell

def Invocation.restore (call : Invocation) (addr : Address) (caller child : Store) : Store :=
  fun i => match call.referent addr i with
    | some j => child j
    | none => caller i

end Vive.C.Scalar
