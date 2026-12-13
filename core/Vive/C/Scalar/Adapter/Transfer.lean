-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter.Syntax
import Vive.C.Scalar.Execution

/-! Parameter binding, preflight and publication for a parsed scalar
    wrapper. The worker has separate storage. The result pointer
    designates a typed object in the caller's store. -/
namespace Vive.C.Scalar

@[simp] def lookupInputs (inputs : List Variable) (xs : List Int) : Lookup
  | .temp i => (inputs[i]?).map fun v => ⟨v.ty, xs[i]?, true⟩
  | .outer _ => none

def Adapter.lookup (a : Adapter) (xs : List Int) : Lookup := lookupInputs a.inputs xs

/-- Tests execute left to right and the first true test refuses the call. -/
def admitted (get : Lookup) : List Expr → Option Bool
  | [] => some true
  | test :: tests => do
    let v ← test.eval get
    if v.val == 0 then admitted get tests else some false

/-- Both private and external stores have typed objects. The success
    path reads the staged local and writes one object through the pointer. -/
def Adapter.publish (a : Adapter) (dest : Nat) (caller work : Store) (target : CType := a.result) : Option Store := do
  let field ← work a.inputs.length
  let n ← field.contents
  let old ← caller dest
  guard (old.ty == target && field.ty == a.result && old.writable)
  return put caller dest ⟨target, some (target.convert n), true⟩

def Adapter.finish (a : Adapter) (dest : Nat) (caller : Store) (ret : Status) (target : CType := a.result) : Status :=
  match ret with
  | .returned false _ => .returned false caller
  | .returned true work =>
    match a.publish dest caller work target with
    | some store => .returned true store
    | none => .undefined
  | other => other

/-- A preflight either returns immediately or initializes the worker frame. -/
def Adapter.start (a : Adapter) (w : Worker B) (xs : List Int) (caller : Store) : Except Status Store :=
  if a.Calls w then
    match admitted (a.lookup xs) a.checks with
    | none => .error .undefined
    | some false => .error (.returned false caller)
    | some true => .ok (w.storage xs)
  else .error .undefined

end Vive.C.Scalar
