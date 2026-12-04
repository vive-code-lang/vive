-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Dispatch

/-! A closed region contributes the label transitions on its
    executed control-flow path. Undefined operands terminate
    the region at the failing label. -/
namespace Vive.C.Views.Mapping
open Scalar (Expr Place)

structure Timed (α : Type) where
  steps : Nat
  result : Option α

def Timed.next (t : Timed α) := {t with steps := t.steps+1}

def Timed.invalid : Timed α := ⟨1,none⟩

def Timed.charge (fee : Nat) (t : Timed α) : Timed α := {t with steps := t.steps + fee}
def Timed.bind (t : Timed α) (f : α → Timed β) : Timed β :=
  match t.result with
  | none => ⟨t.steps,none⟩
  | some a => (f a).charge t.steps

def compute (vars : Vars) (s : Slots) (target : Place) (e : Expr) :=
  (value (lookup vars s) e).bind (putWord vars s target)

end Vive.C.Views.Mapping
