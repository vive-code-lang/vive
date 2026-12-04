-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Formula
import ViveProofs.Renderer.Views.Mapping.Words

/-! Propagate the known word facts through the parsed scalar path.
    Results of either branch satisfy the joined estimate. -/
namespace ViveProofs.Renderer.Views.Mapping.Facts
open Vive C.Views C.Views.Mapping C.Views.Mapping.Facts
open Core.SSA.WordFacts (Matches Known)
variable {frame : C.Views.Mapping.Facts.Frame} {vars : Vars} {slots : Slots}

theorem Agrees.write (live : Agrees frame slots) (check : j < slots.size) (ok : Matches known x) :
    Agrees ((j,known)::frame) (slots.set! j (some (.word x))) := by
  intro i k h
  by_cases eq : i=j
  · subst i
    simp at h
    cases h
    exact ⟨_,by simp [readWord,check],ok⟩
  · have see : frame.lookup i = some k := by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using h
    obtain ⟨y,v,match_⟩ := live see
    exact ⟨y,by simpa [readWord,Ne.symm eq] using v,match_⟩

theorem Agrees.assign_ (live : Agrees frame slots) (h : C.Views.Mapping.compute vars slots dst e = some next) :
    Agrees (C.Views.Mapping.Facts.assign vars frame dst e) next := by
  obtain ⟨x,val,put⟩ := Option.bind_eq_some.mp h
  have ok := amount_ok live val
  unfold C.Views.Mapping.Facts.assign
  cases p : word? vars dst with
  | none => intro _ _ h; contradiction
  | some i =>
    obtain ⟨key,wide⟩ := wide p
    simp only [putWord,key,Option.some_bind,Option.bind_eq_bind,convert,wide,Bool.false_eq_true,if_false] at put
    obtain ⟨_,room,eq⟩ := Option.bind_eq_some.mp put
    cases Option.some.inj eq
    intro pos k
    exact live.write (by unfold guard at room; split at room <;> first | assumption | contradiction) ok

theorem estimate_ok {tree : Tree} (live : Agrees frame slots) (done : (tree.apply vars slots).result = some (status,out))
    (x_ : readWord out 0 = some x) : Matches (estimate tree vars frame) x := by
  induction tree generalizing frame slots with
  | ret _ =>
    cases done
    unfold estimate
    cases h : frame.lookup 0 with
    | none => exact Core.SSA.WordFacts.unknown x
    | some k =>
      obtain ⟨y,e,ok⟩ := live h
      cases Option.some.inj (e.symm.trans x_)
      exact ok
  | jump _ ih => exact ih live done
  | assign p e _ ih =>
    simp only [Tree.apply] at done
    split at done
    · contradiction
    · exact ih (live.assign_ (by assumption)) done
  | fixed | guard_ | call => exact Core.SSA.WordFacts.unknown x
  | branch _ _ _ l r =>
    simp only [Tree.apply] at done
    split at done
    · contradiction
    · exact Core.SSA.WordFacts.joined_left (l live done)
    · exact Core.SSA.WordFacts.joined_right (r live done)

end ViveProofs.Renderer.Views.Mapping.Facts
