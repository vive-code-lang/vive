-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Values
import Vive.Core.Native.ScalarC.Division

/-! A division computes two logical results. Each destination still
declared in the C worker must receive its write after the zero check.
The next label can demand only the results with physical storage. -/
namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped.Body (Vars)
open Vive.C.Scalar (Fragment)
open ScalarC.Workers.Division (workerBlock check small Precision)

def delivered (vs : Vars) (r : Row) (i : Nat) :=
  if (destination vs i).isSome then emit r i .word else erase r i

def division (vs : Vars) (q m : Nat) (x y : Arg) (yes no : Nat) (narrow : Bool) : Option Fragment := do
  return workerBlock (check y) (← (homes vs).arg x) (← (homes vs).arg y)
    (destination vs q) (destination vs m) (C.label yes) (C.label no) narrow

def Divides (w : Context) (pc : Nat) (r : Row) (q m : Nat) (x y : Arg) (yes no : Nat) (f : Fragment) :=
  let vs := w.worker.vars
  Precision (w.words.get.upper? pc) (small f) x y ∧
    hasWord r x ∧ hasWord r y ∧ w.valid q .word ∧ w.valid m .word ∧
    w.next yes (delivered vs (delivered vs r q) m) ∧ w.next no r ∧ division vs q m x y yes no (small f) = some f

instance : Decidable (Divides w pc r q m x y yes no f) := by unfold Divides; infer_instance

end Vive.Core.Native.MappedC.Bodies
