-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Runtime.Model

/-! Execute a parsed vv_rt_loop_span call. The first address is
    calculated either by checked subtraction from an offset or by
    a call to the actual offset helper with a temporary result. -/
namespace Vive.C.Scalar.Ordered.Span
open Vive.C.Views.Runtime (Bindings Body lookup number)

structure Arguments where
  count : UInt64
  extent : UInt64
  width : UInt64
  base : UInt64
  subtractBase : Bool
  scale : UInt64
  subtractOffset : Bool
  offset : UInt64
  down : Bool
  step : UInt64
  deriving Repr, DecidableEq

def Arguments.inputs (a : Arguments) : Bindings :=
  [(.name "count",number a.count),(.name "extent",number a.extent),(.name "width",number a.width),
   (.name "base",number a.base),(.name "subtract_base",truth a.subtractBase),(.name "scale",number a.scale),
   (.name "subtract_offset",truth a.subtractOffset),(.name "offset",number a.offset),(.name "down",truth a.down),
   (.name "step",number a.step)]

structure Function where
  empty : Expr
  subtract : Expr
  invalid : Expr
  first : Expr
  overflow : Expr
  start : Expr
  sign : Expr
  offset : Expr
  finish : Body
  deriving Repr, DecidableEq

def test (env : Bindings) (e : Expr) := (e.eval (lookup env)).map (·.val != 0)
def value (env : Bindings) (e : Expr) := (e.eval (lookup env)).map (fun n => (CType.u64.convert n.val).toNat.toUInt64)

def Function.origin (f : Function) (offset : Body) (env : Bindings) : Option (Option UInt64) := do
  if ← test env f.subtract then
    if ← test env f.invalid then return none
    return some (← value env f.first)
  if ← test env f.overflow then return none
  let args := Runtime.offsetArgs (← value env f.start) (← test env f.sign) (← value env f.offset)
  let out ← Runtime.Body.result "value" args offset
  if !out.admitted then return none
  return some (← out.value)

def Function.call (f : Function) (offset : Body) (a : Arguments) : Option Bool := do
  let env := a.inputs
  if ← test env f.empty then return true
  let some first ← f.origin offset env | return false
  return (← f.finish.eval .specified ((.name "first",number first)::env)).1

end Vive.C.Scalar.Ordered.Span
