-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Fast

/-! Check that the selected shortcut has the same shape as the
    ordinary packed transfer and that the element helper returns
    its input unchanged under the shortcut's actual condition. -/
namespace Vive.C.Views.Mapping

def same (kernel : Kernel) (zero : Bool) : Prop :=
  match kernel.code with
  | .ret true => True
  | .assign dst (.binary .xor (.load (.outer x)) (.load (.outer y))) (.ret true) =>
    zero = true ∧ word? kernel.worker.vars x = some 0 ∧ word? kernel.worker.vars y = some 1 ∧
      word? kernel.worker.vars dst = some 0
  | _ => False
instance : Decidable (same k z) := by unfold same; split <;> infer_instance

def Shortcut.fitted (op : Shortcut) (p : Plan) :=
  match op with
  | .memcpy => p.source = p.target
  | .direct left right => left = p.source ∧ right = p.target
instance : Decidable (Shortcut.fitted op p) := by unfold Shortcut.fitted; split <;> infer_instance

def sameGuard (f : Faster) (p : Plan) := f.whenZero = none ∨ f.whenZero = p.binding.captured.map Prod.snd
instance : Decidable (sameGuard f p) := by unfold sameGuard; infer_instance

def reversible (f : Faster) (method : Method find w p) :=
  f.exit = p.exit ∧ sameGuard f p ∧ f.op.fitted p ∧ fits p.binding.maximum p.source.maxValue ∧ same method.kernel f.whenZero.isSome
instance : Decidable (reversible f m) := by unfold reversible; infer_instance

def eligible (method : Method find w p) : Prop :=
  match p.faster with
  | none => True
  | some f => reversible f method
instance : Decidable (eligible m) := by unfold eligible; split <;> infer_instance

end Vive.C.Views.Mapping
