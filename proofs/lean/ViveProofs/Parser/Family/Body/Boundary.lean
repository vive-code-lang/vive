-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Block

/-! A maximal half-open interval of rows preceding a chosen delimiter.
    The last possible position is the file boundary. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.FamilyBody (next)

namespace Body

structure Interval (lines : Array String) (p : Nat → String → Prop) (first stop : Nat) : Prop where
  order : first ≤ stop
  before : ∀ i, first ≤ i → i < stop → ∃ h : i < lines.size, ¬p i lines[i]
  ending : (h : stop < lines.size) → p stop lines[stop]

theorem Interval.within (h : Interval lines p first stop) (live : first ≤ lines.size) : stop ≤ lines.size := by
  by_cases past : lines.size < stop
  · obtain ⟨lt,_⟩ := h.before lines.size live past; omega
  · omega

theorem Interval.unique (h : Interval lines p first a) (g : Interval lines p first b) : a = b := by
  rcases Nat.lt_trichotomy a b with less | same | more
  · obtain ⟨live,miss⟩ := g.before a h.order less; exact (miss (h.ending live)).elim
  · exact same
  · obtain ⟨live,miss⟩ := h.before b g.order more; exact (miss (g.ending live)).elim

theorem Interval.start (h : Interval lines p first stop) (after_ : first ≤ k) (before_ : k ≤ stop) :
    Interval lines p k stop :=
  ⟨before_,fun i lo hi => h.before i (Nat.le_trans after_ lo) hi,h.ending⟩

abbrev Until (lines : Array String) (p : String → Bool) := Interval lines (fun _ row => p row)

theorem until_next (lines : Array String) (p : String → Bool) (first : Nat) :
    Until lines p first (next lines p first) := by
  rw [next]
  split
  next live =>
    split
    next hit => exact ⟨Nat.le_refl _,by intros; omega,fun _ => hit⟩
    next miss =>
      have rest := until_next lines p (first+1)
      have order := rest.order
      refine ⟨by omega, ?_, rest.ending⟩
      intro j lower upper
      by_cases eq : j = first
      · subst j; exact ⟨live,miss⟩
      · exact rest.before _ (by omega) upper
  next past => exact ⟨Nat.le_refl _,by intros; omega,by intros; omega⟩
termination_by lines.size - first

theorem next_iff : next lines p first = stop ↔ Until lines p first stop :=
  ⟨fun eq => eq ▸ until_next .., (until_next ..).unique⟩

end Body

end ViveProofs.Parser.Family
