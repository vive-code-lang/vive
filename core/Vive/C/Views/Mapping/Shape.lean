-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Fast

/-! Check that the selected shortcut has the same shape as the
    ordinary packed transfer and that the element helper implements
    its word transform under the shortcut's actual condition. -/
namespace Vive.C.Views.Mapping

def same (kernel : Kernel find) (zero : Bool) : Prop :=
  match kernel.code with
  | .ret true => True
  | .assign dst (.binary .xor (.load (.outer x)) (.load (.outer y))) (.ret true) =>
    zero = true ∧ word? kernel.worker.vars x = some 0 ∧ word? kernel.worker.vars y = some 1 ∧
      word? kernel.worker.vars dst = some 0
  | _ => False
instance : Decidable (same k z) := by unfold same; split <;> infer_instance

def extractor (kernel : Kernel find) : Prop :=
  match kernel.code with
  | .assign d (.binary .shr (.load (.outer x)) (.binary .band (.load (.outer y)) (.literal .int 63))) (.assign d' m (.ret true)) =>
    d' = d ∧ m = maskedByte d ∧ word? kernel.worker.vars x = some 0 ∧ word? kernel.worker.vars y = some 1 ∧
      word? kernel.worker.vars d = some 0
  | _ => False
instance : Decidable (extractor k) := by unfold extractor; split <;> infer_instance

def Shortcut.fitted (op : Shortcut) (p : Plan) : Prop :=
  match op with
  | .identity => p.source = p.target ∧ p.guard_.dst = 0
  | .memcpy => p.source = p.target
  | .direct left right => left = p.source ∧ right = p.target
  | .lane width rev => width = p.source.bytes ∧ rev = p.source.bigEndian ∧ p.target = .u8
instance : Decidable (Shortcut.fitted op p) := by unfold Shortcut.fitted; split <;> infer_instance

def sameGuard (f : Faster) (p : Plan) := f.guardWord = none ∨ f.guardWord = p.binding.captured.map Prod.snd
instance : Decidable (sameGuard f p) := by unfold sameGuard; infer_instance

def Shortcut.max (op : Shortcut) (p : Plan) : UInt64 :=
  match op with
  | .lane .. => 255
  | _ => p.source.maxValue

def implements (f : Faster) (method : Method find w p) : Prop :=
  match f.op with
  | .lane .. => f.guardWord.isSome ∧ method.first ∧ extractor method.kernel
  | _ => same method.kernel f.guardWord.isSome
instance : Decidable (implements f m) := by unfold implements; split <;> infer_instance

def shortcutFits (f : Faster) (method : Method find w p) :=
  f.exit = p.exit ∧ sameGuard f p ∧ f.op.fitted p ∧ fits p.binding.maximum (f.op.max p) ∧ implements f method
instance : Decidable (shortcutFits f m) := by unfold shortcutFits; infer_instance

def eligible (method : Method find w p) : Prop :=
  match p.faster with
  | none => True
  | some f => shortcutFits f method
instance : Decidable (eligible m) := by unfold eligible; split <;> infer_instance

end Vive.C.Views.Mapping
