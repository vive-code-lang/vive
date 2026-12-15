-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ordinal.Formula
import Vive.C.Views.Worker.Capacity

/-! The quotient test covers every strided element below the
    bound, including as many trailing bytes as its subtraction
    reserved. Its inclusive byte width may exceed the stride. -/
namespace Vive.Core.Native.ViewC.Ordinal

open C.Views (Vars)
open C.Scalar (Expr)
open C.Views.Preheader (Clause Guard)
open Optimizer.Elision (Form)

def trailing (test_ : C.Views.Capacity.Test) : Loops.Span :=
  ⟨0,0,test_.start+test_.stride.toNat,.lit 0,test_.stride.toNat,0,test_.stride.toNat⟩

def capacity? (vars : Vars) (bound : Expr) (base : Form) : Clause → Option Window
  | .scalar e => do
    let (_,t) ← C.Views.Capacity.Test.pattern? e
    guard (t.stride != 0 && e == t.exprFor bound)
    let index ← C.Views.view? vars t.view
    return ⟨trailing t,base,.term (.size index)⟩
  | _ => none

def capacities (vars : Vars) (g : Guard) (base : Form) : List Window :=
  match g.count with
  | .inline bound _ => (g.before.map Clause.scalar ++ g.after).filterMap (capacity? vars bound base)
  | .runtime .. => []

end Vive.Core.Native.ViewC.Ordinal
