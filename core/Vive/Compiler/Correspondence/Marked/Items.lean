-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Vacant

/-! Frame effects of an indexed exchange. A raw operation may replace
only its container and the exchanged item. The exchange event records
both actual inputs, its outcome, and the two resulting slots. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

private theorem edited (raw : runOp policy slots mem (.exchange buf index elem) = .ok out) :
    out.slots = slots ∨ ∃ x y, out.slots = (slots.set! buf x).set! elem y := by
  simp only [runOp] at raw
  obtain ⟨v,_,rest⟩ := Result.bind_ok raw
  split at rest
  · obtain ⟨i,_,put⟩ := Result.bind_ok rest
    split at put
    · obtain ⟨_,_,done⟩ := Result.bind_ok put
      cases done
      exact .inr ⟨_,_,rfl⟩
    · cases put; exact .inl rfl
  · obtain ⟨⟨n,cells⟩,_,put⟩ := Result.bind_ok rest
    obtain ⟨i,_,write⟩ := Result.bind_ok put
    obtain ⟨w,_,done⟩ := Result.bind_ok write
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    split at done
    · cases done; exact .inr ⟨_,_,rfl⟩
    · cases done; exact .inl rfl

def Registers.updated (regs : Registers) (buf elem i : Nat) :=
  (regs.set! buf (.reply i 0)).set! elem (.reply i 1)

theorem Agrees.updated (agree : Agrees env regs slots)
    (bounds : buf < regs.size ∧ elem < regs.size ∧ buf ≠ elem)
    (reply : env.calls[i]? = some (Exchange.item k buf elem slots out))
    (run : runOp policy slots mem (.exchange buf (.lit k) elem) = .ok out) :
    Agrees env (regs.updated buf elem i) out.slots := by
  obtain ⟨lt,lt',diff⟩ := bounds
  rcases edited run with same | ⟨x,y,moved⟩
  · simp only [same]
    have a : Atom.value env (.reply i 0) = slots[buf]! := by simp [Atom.value,reply,Exchange.item,same]
    have b : Atom.value env (.reply i 1) = slots[elem]! := by simp [Atom.value,reply,Exchange.item,same]
    exact (agree.same a).same b
  · have first : buf < slots.size := agree.size ▸ lt
    have second : elem < slots.size := agree.size ▸ lt'
    have a : Atom.value env (.reply i 0) = x := by
      simp [Atom.value,reply,Exchange.item,moved,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,first,second,diff,Ne.symm diff]
    have b : Atom.value env (.reply i 1) = y := by
      simp [Atom.value,reply,Exchange.item,moved,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,first,second]
    rw [moved]
    exact (agree.put a buf).put b elem

end Vive.Compiler.Correspondence.Marked
