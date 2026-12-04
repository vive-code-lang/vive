-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Arguments

/-! Every initialized word remains a word after the assignments
    in the literal-counted loop. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
open C.Views.Mapping.Fixed (Script section_)
variable {s : Slots}

theorem stored (h : Present s i) (put : putWord vars s p x = some out) : Present out i := by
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

theorem computed (ready : Present s i) (done : compute vars s p e = some out) : Present out i := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp done
  exact stored ready ok

private theorem each (ready : Present s i) (done : Fixed.action cmd vars key s = some out) : Present out i := by
  cases cmd
  · cases done; exact ready
  · exact computed ready done
  · exact computed ready done

private theorem part (ready : Present s i) (done : (section_ cmds vars key s).result = some out) : Present out i := by
  induction cmds generalizing s with
  | nil => cases done; exact ready
  | cons cmd cmds ih =>
    simp only [section_] at done
    split at done
    · contradiction
    · exact ih (each ready (by assumption)) done

private theorem laps {c : Script} (ready : Present s i) (done : (c.laps vars s n).result = some out) : Present out i := by
  induction n generalizing s with
  | zero => cases done; exact ready
  | succ n ih =>
    simp only [Script.laps,Timed.next,Timed.bind] at done
    split at done
    · contradiction
    · exact ih (part ready (by assumption)) done

theorem fixedWord {c : Script} (ready : Present s i) (done : (c.apply vars s).result = some out) : Present out i := by
  simp only [Script.apply] at done
  split at done
  · contradiction
  · exact laps (computed ready (by assumption)) done

end ViveProofs.Renderer.Views.Mapping
