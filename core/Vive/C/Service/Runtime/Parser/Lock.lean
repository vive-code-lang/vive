-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Parser.Fields
import Vive.C.Service.Runtime.Parser.Source

/-!
# Extract a mutex-protected function from its parsed C statements

The lock and unlock must designate the same monitor. A waiting loop
must test its condition before calling pthread_cond_wait with that
monitor and its condition variable. A branch compiles to two
sequences with their shared continuation.
-/
namespace Vive.C.Service.Runtime

namespace Parser
private def update : Statement → Code → Option Code
  | .nil,k => some k
  | .seq a b,k => update b k >>= update a
  | .scope s,k => update s k
  | .choose cond yes no,k => do return .choose (← expression cond) (← update yes k) (← update no k)
  | .act a,k => do return .put (← action a) k
  | _ ,_ => none

private def line : Statement → Code → Option Code
  | .native (.decl name val),k => do return .put (.let_ (← field (.name name)) (← expression val)) k
  | op,k => update op k

private def access (fn : String) : Statement → Option Monitor
  | .act (.discard (.invoke id (.cons lock .nil))) => if fn == id then mutex lock else none
  | _ => none

private def wait (on_ : Monitor) : Statement → Option Expr
  | .repeat_ (some test) true (.act (.discard (.invoke "pthread_cond_wait" (.cons cv (.cons lock .nil))))) .nil => do
    guard (condition cv == some on_ && mutex lock == some on_)
    expression test
  | _ => none

private def protect (body : List Statement) : Option (Option Monitor × Option Expr × List Statement) := do
  let first::tail := body | return (none,none,[])
  let some lock := access "pthread_mutex_lock" first | return (none,none,body)
  let last::before := tail.reverse | none
  guard (access "pthread_mutex_unlock" last == some lock)
  match before.reverse with
  | [] => return (some lock,none,[])
  | head::rest =>
    if let some cond := wait lock head then return (some lock,some cond,rest)
    return (some lock,none,head::rest)

private def result (m : Method) (stmts : List Statement) : Option (List Statement × Option Expr) := do
  if m.result == "void" then return (stmts,none)
  let .native (.return_ val) :: rest := stmts.reverse | none
  return (rest.reverse,some (← expression val))

def read (ls : List String) (method : Method) : Option Program := do
  let (code,ret) ← result method (← body ls method)
  let (lock,test,updates) ← protect code
  let block ← updates.foldrM line Code.end_
  return ⟨lock,test,block,ret⟩

end Parser

end Vive.C.Service.Runtime
