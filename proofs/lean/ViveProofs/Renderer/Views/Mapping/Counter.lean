-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.March
import ViveProofs.Renderer.Views.Mapping.Expressions

/-! The counted cell is initialized at zero and incremented
    precisely as many times as the command list specifies. -/
namespace ViveProofs.Renderer.Views.Mapping.Counter
open Vive C.Views C.Views.Mapping C.Views.Program
open C.Views.Mapping.Fixed (Rows section_ ticks)
variable {w : Worker} {s u : Slots} {x : UInt64}

private theorem shifted (written : putWord vars s p v = some t) :
    ∃ k, number? vars p = some k ∧ k < s.size ∧ t = s.set! k (some (.word (convert (word32 vars k) v))) := by
  obtain ⟨i,key,finish⟩ := Option.bind_eq_some.mp written
  obtain ⟨_,ok,eq⟩ := Option.bind_eq_some.mp finish
  exact ⟨i,key,by unfold guard at ok; split at ok <;> first | assumption | contradiction,(Option.some.inj eq).symm⟩

theorem written (key : word? vars p = some pos) (val : C.Views.value (lookup vars s) e = some x)
    (wrote : compute vars s p e = some t) : readWord t pos = some x := by
  obtain ⟨number,full⟩ := wide key
  unfold compute at wrote
  rw [val,Option.some_bind] at wrote
  obtain ⟨k,eq,ok,rfl⟩ := shifted wrote
  cases Option.some.inj (number.symm.trans eq)
  simp [readWord,ok,convert,full]

private theorem retained (other : number? vars p ≠ some pos) (wrote : compute vars s p e = some t) :
    readWord t pos = readWord s pos := by
  obtain ⟨_,_,put⟩ := Option.bind_eq_some.mp wrote
  obtain ⟨k,eq,ok,rfl⟩ := shifted put
  have no : k ≠ pos := fun h => other (h ▸ eq)
  simp [readWord,no]

theorem final_ (key : word? w.vars p = some k) (rows : Rows w p k exit l ops) (read : readWord s k = some x)
    (done : (section_ ops w.vars p s).result = some u) : readWord u k = some (x + (ticks ops).toUInt64) := by
  induction rows generalizing s x with
  | done => cases done; simpa [ticks] using read
  | jump _ _ ih => exact ih read done
  | set _ sep _ ih =>
    simp only [section_,Fixed.action] at done
    split at done
    · contradiction
    · rename_i slots applied
      exact ih ((retained sep applied).trans read) done
  | increment _ tail ih =>
    simp only [section_,Fixed.action] at done
    split at done
    · contradiction
    · rename_i slots applied
      have value := integer (CountedLoop.increased (Renderer.Views.cell key read))
      have next := written key value applied
      simpa [ticks,UInt64.add_assoc,UInt64.add_comm] using ih next done

end ViveProofs.Renderer.Views.Mapping.Counter
