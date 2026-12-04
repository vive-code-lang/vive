-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import ViveProofs.Libraries.Slices.Keys

/-! Lift a worker for one compiler-recognized key plan to a
    contract for every input of the declared type. The nominal
    declaration fixes the key traversal uniquely. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Keyed
open StructuralKeys (Plan Declared Use)
variable {rs : List Record} {ty : Ty} {I : Plan → Type}
abbrev Model (I : Plan → Type) := (k : Plan) → I k → Requirement
structure Request (rs : List Record) (ty : Ty) (I : Plan → Type) where
  key : Plan
  use_ : Use
  declared : Declared rs use_ ty key
  input : I key
def spec (model : Model I) (r : Request rs ty I) := model r.key r.input
abbrev Verified (model : Model I) (rs : List Record) (ty : Ty) :=
  Guarantee.postcondition.Proof (@spec rs ty I model)
def worker {model : Model I} (proof : Declared rs u ty k)
    (result : ∀ x, (model k x).run p q) : Verified model rs ty p q := ⟨by
  rintro ⟨key,use,declared,x⟩
  obtain rfl := proof.unique declared
  exact result x⟩
def make (name domain result failure frame : String) (model : Model I)
    (inspect : (p : Vive.Core.Checked) → (q : CheckedProc) → Option (Verified model rs ty p q)) :=
  relation name domain result failure frame (@spec rs ty I model) inspect
def decides (p : RunPolicy) (m : Reference.Memory) (f : Option Reference.Value → Reference.Slots) (predicate : Prop) : Requirement :=
  ⟨f none,m,p,Slices.decision f m predicate⟩
theorem decision (h : Slices.Decides prog pol q m f pred) : (decides pol m f pred).run prog q := by
  obtain ⟨fuel,b,run_,fact⟩ := h
  exact ⟨fuel,true,_,m,run_,b,rfl,rfl,rfl,fact⟩
end Catalog.Keyed

end ViveProofs.Libraries.Authored
