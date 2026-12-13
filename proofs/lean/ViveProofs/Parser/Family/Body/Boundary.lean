-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Block

/-! A maximal half-open interval of rows preceding a chosen delimiter.
    The last possible position is the file boundary. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.FamilyBody (seek next content after nextStart firstStart?)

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

theorem depth_restart (ordered : first ≤ cut) (atZero : depth lines first cut = 0) (end_ : cut ≤ i) :
    depth lines first i = depth lines cut i := by
  induction end_ with
  | refl => rw [initial,atZero]
  | @step i lower ih =>
    have lo : cut ≤ i := lower
    rw [depth,if_neg (by omega),ih,depth,if_neg (by omega)]

theorem depth_trivia (ordered : first ≤ i) (before_ : i ≤ j)
    (none_ : ∀ k, i ≤ k → k < j → ∃ h : k < lines.size, ¬content lines[k]) :
    depth lines first j = depth lines first i := by
  induction before_ with
  | refl => rfl
  | @step j lo ih =>
    obtain ⟨live,miss⟩ := none_ j lo (by omega)
    rw [depth_next (Nat.le_trans ordered lo) live,after,if_neg miss,ih (fun k a b => none_ k a (by omega))]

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

private theorem first_eq : firstStart? lines p = if nextStart lines p 0 < lines.size then some (nextStart lines p 0) else none := by
  unfold firstStart?
  split
  · rfl
  next miss =>
    split
    next live =>
      have h := ((until_start lines p 0).ending live).2
      exact (miss (Array.any_eq_true.mpr ⟨_,live,h⟩)).elim
    · rfl

theorem first_none : firstStart? lines p = none ↔ ∀ i (live : i < lines.size), ¬At lines 0 p i lines[i] := by
  have u := until_start lines p 0
  rw [first_eq]
  split
  next live => simp only [reduceCtorEq,false_iff]; exact fun bad => bad _ live (u.ending live)
  next past =>
    constructor
    · intro _ i live; exact (u.before i (Nat.zero_le _) (by omega)).choose_spec
    · intro _; rfl

theorem first_hit : firstStart? lines p = some i ↔ i < lines.size ∧ UntilStart lines p 0 i := by
  have u := until_start lines p 0
  rw [first_eq]
  constructor
  · split
    next live => intro eq; cases eq; exact ⟨live,u⟩
    next past => intro eq; cases eq
  · rintro ⟨live,v⟩; rw [u.unique v,if_pos live]

end Body

end ViveProofs.Parser.Family
