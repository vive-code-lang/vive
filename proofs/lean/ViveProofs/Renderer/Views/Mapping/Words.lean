-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Kernel

/-! A scalar element worker preserves the word type of every initialized
    argument even when it overwrites a pointer parameter. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping

def Present (s : Slots) (i : Nat) := ∃ v : UInt64, readWord s i = some v

private theorem stored (h : Present s i) (put : putWord vars s p x = some out) : Present out i := by
  obtain ⟨j,_,more⟩ := Option.bind_eq_some.mp put
  obtain ⟨_,ok,eq⟩ := Option.bind_eq_some.mp more
  cases Option.some.inj eq
  have bound : j < s.size := by unfold guard at ok; split at ok <;> first | assumption | contradiction
  by_cases same : i=j
  · subst j
    refine ⟨convert (word32 vars i) x,?_⟩
    simp [readWord,bound]
  · obtain ⟨v,seen⟩ := h
    exact ⟨v,by simpa [readWord,Ne.symm same] using seen⟩

theorem word {t : Tree} (h : Present s i) (done : (t.apply vars s).result = some (ok,out)) : Present out i := by
  induction t generalizing s with
  | ret _ => cases done; exact h
  | jump _ ih => exact ih h done
  | assign p e _ ih =>
    simp only [Tree.apply] at done
    split at done
    · contradiction
    · rename_i vals wrote
      obtain ⟨v,_,upd⟩ := Option.bind_eq_some.mp wrote
      exact ih (stored h upd) done
  | branch _ _ _ l r =>
    simp only [Tree.apply] at done
    split at done
    · contradiction
    · exact l h done
    · exact r h done

theorem first {k : Kernel} (ret : (k.invoke x cap).result = some (ok,out)) : Present out 0 := by
  apply word _ ret
  refine ⟨x,?_⟩
  cases cap <;> simp [initial,arguments,readWord,inherit,Value.inherit,Array.getElem?_append]

theorem second {k : Kernel} (ret : (k.invoke x (some y)).result = some (ok,out)) : Present out 1 := by
  apply word _ ret
  refine ⟨y,?_⟩
  simp [initial,arguments,readWord,inherit,Value.inherit,Array.getElem?_append]

end ViveProofs.Renderer.Views.Mapping
