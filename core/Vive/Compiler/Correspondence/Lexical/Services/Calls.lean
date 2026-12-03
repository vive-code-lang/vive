-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Services.Protocol

/-! Nested provider calls bind a complete word frame. The status word
    selects the caller continuation and the active formal words at
    that exit are rebound before the continuation executes. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
namespace Services

structure Callable where
  roles : List WordRole
  body : Scalar

abbrev Calls := String → Result Callable

def external (f : HostFrame) : Callable := ⟨f.formals,.invoke (.foreign f) [.var .actuals]⟩

private def lane (i : Nat) := Scalar.project ⟨i,.atom .word⟩ (.var .subject)

private def rebind (c : Callable) (args : List Nat) (status : Bool) (body : Scalar) :=
  (c.roles.zip args).zipIdx.foldr (fun ((role,k),i) tail =>
    if role.live status then .withVar (.slot k) (lane (i+1)) tail else tail) body

def Callable.invoke (c : Callable) (args : List Nat) (yes no : Scalar) : Scalar :=
  let values := c.roles.zipWith (fun r i => if r.entry then slot i else .lit 0) args
  let next := Scalar.choose (lane 0) (rebind c args true yes) (rebind c args false no)
  .withVar .subject (.isolated (.tuple values) c.body) next

def parameters (roles : List WordRole) : Inputs :=
  {words := roles.zipIdx.filterMap (fun (r,i) => if r.entry then some (i,actual i) else none)}

def reply (roles : List WordRole) : Return := fun ok =>
  let fields := roles.zipIdx.map (fun (r,i) => if r.live ok then slot i else .lit 0)
  .ok (.tuple (.lit (boolWord ok)::fields))

end Services

end Vive.Compiler.Correspondence.Lexical
