-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! A value input or staged result names a public formal. A fresh
    expansion pairs that formal with a local of the same type. -/
namespace Vive.Core.Check.Working

def Twin (args locals : List Slot) (name : String) :=
  ∃ s ∈ args, s.name = name ∧ ∃ t ∈ locals, s.ty = t.ty

def Twins (d : Proc) := ∀ n ∈ d.valueInputs ++ d.stagedResults, Twin d.args d.locals n

def Registered (d : Proc) := d.valueInputs ++ d.stagedResults ⊆ d.args.map (·.name)

instance : Decidable (Registered d) := by unfold Registered; infer_instance

theorem Twin.name (h : Twin args locals n) : n ∈ args.map (·.name) := by
  obtain ⟨s,mem,eq,_⟩ := h
  exact List.mem_map.mpr ⟨s,mem,eq⟩

theorem Twins.registered (h : Twins d) : Registered d := fun _ m => (h _ m).name

end Vive.Core.Check.Working
