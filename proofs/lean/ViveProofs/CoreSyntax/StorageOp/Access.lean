-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Operands
import ViveProofs.CoreSyntax.StorageOp.Scope

/-! Access to a referenced slot exposes its element type.
    Property obligations are generated for the observed type
    in the concrete record environment. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core
open Check (OperandScope refElem)
open Requirements (Property)

theorem referent_iff : refElem s i = .ok ty ↔ (s.slot i).ty = .ref ty := by
  unfold refElem
  dsimp only
  split <;> simp_all [pure,Except.pure,throw]

def Admits (records : List Record) (k : Property) (t : Ty) :=
  ∃ params, k.parameters records t = some params

theorem admits_iff : Property.check k records t = .ok () ↔ Admits records k t := by
  unfold Property.check Admits
  cases Property.parameters records k t <;> simp [throw,pure,Except.pure]

theorem requires_iff : (∃ u, Property.check k records t = .ok u) ↔ Admits records k t :=
  ⟨fun ⟨_,h⟩ => admits_iff.mp h,fun h => ⟨(),admits_iff.mpr h⟩⟩

end ViveProofs.CoreSyntax.StorageOp
