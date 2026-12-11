-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.Surface.Operations.Elaborate

/-! Source correspondence for accepted provider units. -/
namespace Vive.Surface.Operations

open Vive.Core.Result (bind_ok)

/-- The selected context preserves the authored declaration, provider
    namespace and resolver. -/
theorem Plan.selected {reserved : String → Bool}
    (h : Plan.selectProvider path op resolve reserved = .ok c) :
    c.parsed = op ∧ c.resolve = resolve ∧ ∃ name, op.target.text.splitOn "." = ["core",name] := by
  unfold Plan.selectProvider at h
  split at h
  · have target : ∃ name, op.target.text.splitOn "." = ["core",name] := ⟨_,by assumption⟩
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      split at h
      · cases h
      · cases h; exact ⟨rfl,rfl,target⟩
  · cases h

theorem elaborate_source {reserved : String → Bool} (result : elaborate source s resolve reserved = .ok u) :
    u.authored = s ∧ u.signatures = resolve := by
  unfold elaborate at result
  obtain ⟨ctx,selected,rest⟩ := bind_ok result
  obtain ⟨⟨frame,entry⟩,_,rest⟩ := bind_ok rest
  obtain ⟨⟨_,body⟩,_,rest⟩ := bind_ok rest
  obtain ⟨output,_,done⟩ := bind_ok rest
  obtain ⟨parsed,resolver,_⟩ := Plan.selected selected
  rw [← Except.ok.inj done]
  exact ⟨output.property.1.trans parsed, output.property.2.trans resolver⟩

end Vive.Surface.Operations
