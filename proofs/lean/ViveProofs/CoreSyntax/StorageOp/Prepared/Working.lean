-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Scope
import Vive.Core.Check.Declared.BindingNames

/-! The body scope substitutes a private destination for each
    incoming value or staged result. Its working local inherits
    the spelling of the corresponding public formal. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core ValueInputs

private theorem incoming (name : Spelling n) : Spelling (formalName values staged n) := by
  unfold formalName
  split
  · right; reserved_word "(value"
  split
  · right; reserved_word "(result"
  · exact name

private theorem stored (f g : String → Bool) (h : Bindings d) (name : Spelling n) :
    Spelling (((d.valueInputs.find? f).orElse fun _ => d.stagedResults.find? g).getD n) := by
  cases first : d.valueInputs.find? f with
  | some x => exact h _ (List.mem_append_left _ (List.mem_of_find?_eq_some first))
  | none =>
    change Spelling ((d.stagedResults.find? g).getD n)
    cases last : d.stagedResults.find? g with
    | some x => exact h _ (List.mem_append_right _ (List.mem_of_find?_eq_some last))
    | none => exact name

theorem working (slots : Scope d) (h : Bindings d) : Scope (bodyScope d) := by
  suffices h : ∀ n ∈ Check.names (bodyScope d), Spelling n from List.forall_mem_map.mp h
  rw [←workingNames_eq,workingNames,List.forall_mem_append,List.forall_mem_map,List.forall_mem_map]
  exact ⟨fun s mem => incoming (slots.args s mem),fun s mem => stored _ _ h (slots.locals s mem)⟩

end ViveProofs.CoreSyntax.StorageOp.Prepared
