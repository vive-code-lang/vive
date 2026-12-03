-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Radical

/-!
# Square root under the ambient rounding mode

The class of the decoded operand selects a special result or a
positive radical. Special results preserve both signs of zero and
positive infinity. Negative nonzero operands and NaNs give a quiet
NaN. A positive finite result belongs to the directed radical cell
and has a normal representation. Nearest agrees with ordinary sqrt.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Floating

def finishRoot (p : Precision) (mode : Mode) : Root → Raw p
  | .known x => finish p mode x
  | .radical n t => radical p (modeDirection mode false) n t

def RootResult (p : Precision) (mode : Mode) (r : Root) (raw : Raw p) :=
  match r with
  | .known x => Result p mode x raw
  | .radical n t => RadicalResult p (modeDirection mode false) n t raw

def RootAccepts (p : Precision) (mode : Mode) (r : Root) (raw : Raw p) :=
  match r with
  | .known x => Accepts p mode x raw
  | .radical n t => RadicalResult p (modeDirection mode false) n t raw

theorem finishRoot_iff (valid : (r : Root).valid p) : finishRoot p mode r = raw ↔ RootResult p mode r raw := by
  cases r with
  | known => exact finish_iff valid
  | radical n t =>
    have h := radical_spec (dir := modeDirection mode false) valid.2 valid.1
    exact ⟨fun eq => eq ▸ h, h.unique⟩

theorem finishRoot_nearest (valid : (r : Root).valid p) : Root.bits p r (finishRoot p .nearest r) := by
  cases r with
  | known => exact (finish_nearest valid).mp rfl
  | radical => exact (radical_spec valid.2 valid.1).nearest

theorem finishRoot_accepts (valid : (r : Root).valid p) :
    agrees p (finishRoot p mode r) raw ↔ RootAccepts p mode r raw := by
  cases r with
  | known => exact finish_accepts valid
  | radical n t =>
    let k := Root.radical n t
    have h : RadicalResult p (modeDirection mode false) n t (finishRoot p mode k) :=
      radical_spec valid.2 valid.1
    have hi := (h.normal valid.1 valid.2).2
    have no : ¬ IsNaN p (finishRoot p mode k) := by unfold IsNaN; dsimp only; omega
    change agrees p (finishRoot p mode k) raw ↔ RootResult p mode k raw
    simpa [agrees_iff, Admits, no] using (finishRoot_iff (r := k) (mode := mode) (raw := raw) valid)

def sqrt (p : Precision) (mode : Mode) (x : Raw p) := finishRoot p mode (root p x)

theorem sqrt_iff (p : Precision) (mode : Mode) (x raw : Raw p) :
    sqrt p mode x = raw ↔ RootResult p mode (root p x) raw := finishRoot_iff (root_valid ..)

theorem sqrt_permits (p : Precision) (mode : Mode) (x raw : Raw p) :
    agrees p (sqrt p mode x) raw ↔ RootAccepts p mode (root p x) raw := finishRoot_accepts (root_valid ..)

theorem sqrt_nearest (p : Precision) (x : Raw p) : sqrt p .nearest x = Vive.IEEE.sqrt p x :=
  ((Floating.sqrt_iff p x _).mpr (finishRoot_nearest (root_valid ..))).symm

end ViveProofs.Arithmetic.Ambient
