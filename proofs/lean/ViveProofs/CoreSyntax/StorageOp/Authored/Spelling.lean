-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Tokens

/-! A private binding has a bare head followed by a space.
    Its spelling remains private when a field path is appended. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored

def Private (s : String) := ∃ head : String, Bare head.toList ∧ Spaced head s

macro "reserved_word " head:str : tactic => `(tactic| exact ⟨$head,by unfold Bare; decide,_,rfl⟩)

theorem Private.unwritten (h : Private n) : ¬Token n :=
  let ⟨head,bare,gap⟩ := h; spaced head bare gap

theorem Private.append (h : Private n) (suffix : String) : Private (n ++ suffix) := by
  obtain ⟨head,bare,tail,e⟩ := h
  refine ⟨head,bare,tail ++ suffix.toList,?_⟩
  change n.toList ++ suffix.toList = _
  rw [e,List.append_assoc]; rfl

def Original (s : String) := Header.Name s ∨ Private s

theorem Original.visible (h : Original n) : Visible n := fun w => h.elim id (fun p => (p.unwritten w).elim)

theorem original (h : Schemas.Groups.Generated n) : Original n := by
  rcases h with name | ⟨k,_,rfl⟩
  · exact .inl name
  · right; reserved_word "(private"

end ViveProofs.CoreSyntax.StorageOp.Authored
