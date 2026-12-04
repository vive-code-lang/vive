-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.ABI

/-! The logical publication contract is exactly the layout seen by the caller, including frame arity. If the observed slots satisfy this layout they serve as their own staged values. This lets an interpreted provider establish the ABI contract directly from its physical output. -/
namespace Vive.Core.Reference.Library.Dialogue

def Matches (r : Replies) (args : Slots) (ok : Bool) (out : Slots) :=
  out.size = (r.on ok).size ∧ (r.on ok).holds args out

private theorem selected : (abi d).on ok = layout d ok := by cases ok <;> rfl

private theorem match_slot (h : Matches (abi d) args ok slots) (hit : d.args[i]? = some s) :
    (Output.declared d ok s i).matches args slots[i]! := by
  obtain ⟨n,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have pick := h.2
  rw [selected] at pick
  simpa [layout] using pick i (by simp [layout,n])

theorem Matches.published (h : Matches (abi d) args ok slots) : Published d args ok slots := by
  refine ⟨slots,?_,?_⟩
  · intro s i chosen
    obtain ⟨hit,absent,live⟩ := Foreign.mem_exitWrites.mp chosen
    have present : d.liveOnExit ok s := by simpa [Proc.liveOnExit] using live
    have v := match_slot h hit
    simp only [Output.declared,present,absent,Bool.false_eq_true,↓reduceIte] at v
    by_cases scalar : s.ty = .word
    · rw [if_pos scalar] at v
      obtain ⟨w,at_⟩ := v
      exact ⟨_,at_,fun _ => ⟨w,rfl⟩⟩
    · rw [if_neg scalar] at v
      obtain ⟨w,at_⟩ := v
      exact ⟨_,at_,fun t => (scalar t).elim⟩
  · have count : slots.size = d.args.length := by simpa [selected,layout] using h.1
    apply Array.ext (by simp [count,Provider.commit])
    intro i l r
    have ix : i < d.args.length := by omega
    have at_ := match_slot h (getElem?_pos d.args i ix)
    rw [←getElem!_pos slots i l,←getElem!_pos (Provider.commit d args slots ok) i r,Provider.commit_at (getElem?_pos d.args i ix)]
    unfold Output.declared at at_
    split <;> rename_i live
    · rw [if_pos live] at at_
      split
      · rw [if_pos ‹_›] at at_; exact at_
      · rfl
    · rw [if_neg live] at at_; exact at_

theorem published_iff : Published d args ok slots ↔ Matches (abi d) args ok slots := by
  constructor
  · intro h
    refine ⟨?_,h.layout⟩
    obtain ⟨_,_,rfl⟩ := h
    simp [Provider.commit,selected,layout]
  · exact Matches.published

end Vive.Core.Reference.Library.Dialogue
