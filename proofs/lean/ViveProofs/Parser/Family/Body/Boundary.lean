-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Block

/-! A maximal half-open interval of rows preceding a chosen delimiter.
    The last possible position is the file boundary. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.FamilyBody (seek next content after nextStart)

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
  rw [next,seek]
  simp only [beq_self_eq_true,Bool.true_and]
  split
  next live =>
    split
    next hit => exact ⟨Nat.le_refl _,by intros; omega,fun _ => hit⟩
    next miss =>
      have rest := until_next lines p (first+1)
      refine ⟨Nat.le_trans (by omega) rest.order,?_,rest.ending⟩
      intro j lower upper
      by_cases eq : j = first
      · subst j; exact ⟨live,miss⟩
      · exact rest.before _ (by omega) upper
  next past => exact ⟨Nat.le_refl _,by intros; omega,by intros; omega⟩
termination_by lines.size - first

theorem next_iff : next lines p first = stop ↔ Until lines p first stop :=
  ⟨fun eq => eq ▸ until_next .., (until_next ..).unique⟩

def depth (lines : Array String) (first : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if i < first then 0 else after lines[i]! (depth lines first i)

theorem initial : depth lines i i = 0 := by
  cases i <;> simp [depth]

theorem depth_next (lo : first ≤ i) (live : i < lines.size) :
    depth lines first (i+1) = after lines[i] (depth lines first i) := by
  rw [depth,if_neg (by omega),getElem!_pos lines i live]

def At (lines : Array String) (first : Nat) (p : String → Bool) (i : Nat) (row : String) :=
  depth lines first i = 0 ∧ p row

abbrev UntilStart (lines : Array String) (p : String → Bool) (first : Nat) :=
  Interval lines (At lines first p) first

private theorem walk (lines : Array String) (p : String → Bool) (lo : first ≤ i) :
    Interval lines (At lines first p) i (nextStart lines p i (depth lines first i)) := by
  rw [nextStart,seek]
  split
  next live =>
    simp only [Bool.and_eq_true,beq_iff_eq]
    split
    next hit => exact ⟨Nat.le_refl _,by intros; omega,fun _ => hit⟩
    next miss =>
      rw [←depth_next lo live]
      have rest := walk lines p (show first ≤ i+1 by omega)
      refine ⟨Nat.le_trans (by omega) rest.order,?_,rest.ending⟩
      intro j lower upper
      by_cases eq : j = i
      · subst j; exact ⟨live,miss⟩
      · exact rest.before j (by omega) upper
  next past => exact ⟨Nat.le_refl _,by intros; omega,by intros; omega⟩
termination_by lines.size-i

theorem until_start (lines : Array String) (p : String → Bool) (first : Nat) :
    UntilStart lines p first (nextStart lines p first) := by
  have t := walk lines p (Nat.le_refl first)
  rw [initial] at t
  exact t

end Body

end ViveProofs.Parser.Family
