-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Store

namespace Vive.Core.Reference.OctetLifetime
namespace Store
variable {s t : Store} {i r : Nat}

theorem mark_read (s : Store) (r i : Nat) :
    (s.mark r).read i = if i = r then none else s.read i := by
  by_cases e : r = i
  · subst i; simp [mark,read,Std.HashSet.contains_insert]
  · simp [mark,read,Std.HashSet.contains_insert,Array.set!_eq_setIfInBounds,e,Ne.symm e]

theorem Packed.mark (ok : s.Packed) (room : r+1 < s.fst.size) : (s.mark r).Packed := by
  constructor
  · intro i yes
    simp only [Store.mark,Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,Array.set!_eq_setIfInBounds,
      Array.size_setIfInBounds] at yes ⊢
    rcases yes with here | previous
    · omega
    · exact ok.bounds _ previous
  · simp [Store.mark,Array.set!_eq_setIfInBounds,Std.HashSet.contains_insert,show r ≠ s.fst.size-1 by omega,ok.tail]

theorem Packed.shorten (ok : s.Packed) : s.shorten.Bounded := by
  intro i before
  have present := ok.bounds i before
  have diff : i ≠ s.fst.size-1 := by rintro rfl; exact Bool.noConfusion (before.symm.trans ok.tail)
  simp only [Store.shorten,Array.size_pop]
  omega

theorem shorten_read (s : Store) (i : Nat) :
    s.shorten.read i = if i = s.last then none else s.read i := by
  by_cases lt : i < s.fst.size-1
  · simp [shorten,read,last,lt,show i ≠ s.fst.size-1 by omega,show i < s.fst.size by omega,Array.getElem?_pop]
  · have out_ := outside (s := s.shorten) (i := i) (by simpa [shorten] using Nat.le_of_not_gt lt)
    rw [out_]
    split
    · rfl
    · exact (outside (by unfold last at *; omega)).symm

theorem Bounded.absorb (h : s.Bounded) : s.absorb.Bounded := by
  intro i yes
  simp [Store.absorb,last,Std.HashSet.contains_erase] at yes ⊢
  have := h _ yes.2
  omega

theorem absorb_read (s : Store) (hole : s.snd.contains s.last) : s.absorb.read = s.read := by
  funext i
  by_cases eq : s.last = i
  · subst i
    rw [outside (s := s.absorb) (by simp [absorb,last])]
    simp [read,hole]
  · have same := shorten_read s i
    simpa [shorten,absorb,read,Std.HashSet.contains_erase,eq,Ne.symm eq] using same

theorem trimmed (s : Store) : s.trim.read = s.read ∧ (s.Bounded → s.trim.Packed) := by
  fun_induction trim s with
  | case1 s h ih =>
    rw [trim.eq_def,dif_pos h]
    simp only [Bool.and_eq_true] at h
    exact ⟨ih.1.trans (absorb_read s h.2),fun well => ih.2 well.absorb⟩
  | case2 s h =>
    rw [trim.eq_def,dif_neg h]
    refine ⟨rfl,fun well => ⟨well,?_⟩⟩
    cases empty_ : s.snd.isEmpty
    · simpa [empty_] using h
    · exact Std.HashSet.contains_of_isEmpty empty_

theorem retire_read (s : Store) (r i : Nat) : (s.retire r).read i = if i = r then none else s.read i := by
  simp only [retire,beq_iff_eq]
  split
  · rw [(trimmed _).1,shorten_read,show s.last = r by unfold last; omega]
  · exact s.mark_read _ _

theorem Packed.retire (ok : s.Packed) (bound : i < s.fst.size) : (s.retire i).Packed := by
  simp only [Store.retire,beq_iff_eq]
  split
  · exact (trimmed _).2 ok.shorten
  · exact ok.mark (by omega)

end Store
end Vive.Core.Reference.OctetLifetime
