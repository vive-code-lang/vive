-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.SlotCounts
import Vive.Core.Typing.Environment
import Vive.Core.Typing.Records
import Vive.Core.ValueInputs

/-! Sharing a scalar actual requires read-only forwarding. Two windows
    can have different byte ranges and still alias one auxiliary bank. -/
namespace Vive.Core.Typing

attribute [local instance] decideDistinct

abbrev Input := String × Nat
abbrev Shared := Std.HashSet Input

def repeated : Instr → List Input
  | .step (.call n _ xs _) .. =>
    if xs.Nodup then [] else withRepeatedSlots 0 xs fun shared =>
      xs.zipIdx.filterMap fun (i,j) => if shared i then some (n,j) else none
  | _ => []

def forwards (pos : Nat) : Instr → List Input
  | .step (.call n _ args _) .. =>
    args.zipIdx.filterMap fun (i,j) => if i == pos then some (n,j) else none
  | _ => []

private def keepsBank (i : Nat) : Op → Prop
  | .bank (.save j _) | .bank (.restore _ j) => i ≠ j
  | .bank .cleanup => False
  | .move a b => i ≠ a ∧ i ≠ b
  | _ => True

private instance : Decidable (keepsBank i op) := by unfold keepsBank; split <;> infer_instance

def Keeps (q : Proc) (pos : Nat) (ty : Ty) : Instr → Prop
  | .step op .. =>
    if ty.isByteView then keepsBank pos op else
      ((op matches .bank .cleanup) → ValueInputs.retained q pos) ∧
      ∀ v ∈ (operands op).1, v.2 = pos → (v.1 matches .read | .address | .actual)
  | _ => True

instance : Decidable (Keeps q pos ty ins) := by unfold Keeps; split <;> infer_instance

def ProviderKeeps (q : Proc) (pos : Nat) (s : Slot) : Prop :=
  match q.nativeLeaf with
  | some (.linked w) => if s.ty.isByteView then pos ∉ w.byteBankWrites else pos ∈ w.readOnly
  | some _ => s.ty.isByteView ∨ (s.live ∧ q.liveOnExit true s ∧ q.liveOnExit false s)
  | none => s.ty.isByteView ∨ (s.live ∧ (s.ty.isScalar ∨ (s.ty matches .var _)))

instance : Decidable (ProviderKeeps q n s) := by unfold ProviderKeeps; split <;> infer_instance

def Retains (p : Checked) (active : String → Nat → Bool) (inputs : Shared) : Prop :=
  ∀ key ∈ inputs.toList, Found (p.findProc? key.1) fun q => Found q.decl.args[key.2]? fun s =>
    ProviderKeeps q.decl key.2 s ∧ ∀ site ∈ q.code.toList.zipIdx, active key.1 site.2 →
      Keeps q.decl key.2 s.ty site.1 ∧ (∀ child ∈ forwards key.2 site.1, child ∈ inputs)

instance : Decidable (Retains p active inputs) := by unfold Retains; infer_instance

end Vive.Core.Typing
