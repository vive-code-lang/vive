-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Store

namespace Vive.Core.Reference.OctetLifetime
namespace Store
variable {s t : Store} {i r : Nat}

def mark (s : Store) (r : Nat) : Store := ⟨s.fst.set! r ByteArray.empty,s.snd.insert r⟩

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

def last (s : Store) := s.fst.size-1

def shorten (s : Store) : Store := ⟨s.fst.pop,s.snd⟩
def absorb (s : Store) : Store := ⟨s.fst.pop,s.snd.erase s.last⟩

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

def tick (_ : Nat) (s : Store) : Result (ForInStep Store) :=
  if !s.snd.contains s.last then pure (.done s) else pure (.yield s.absorb)

private theorem exhausted (h : s.snd.size = 0) : s.snd.contains s.last = false := by
  apply Std.HashSet.contains_of_isEmpty
  simp [Std.HashSet.isEmpty_eq_size_eq_zero,h]

/-- The executable loop has exactly enough iterations to remove all
    trailing holes. Every iteration leaves all occupied bytes intact. -/
theorem trimmed (well : s.Bounded) {ticks : List Nat} (enough : s.snd.size ≤ ticks.length)
    (run : forIn ticks s tick = .ok t) : t.Packed ∧ t.read = s.read := by
  induction ticks generalizing s with
  | nil =>
    cases run
    exact ⟨⟨well,exhausted (by simpa using enough)⟩,rfl⟩
  | cons i rest ih =>
    rw [List.forIn_cons] at run
    cases last_ : s.snd.contains s.last <;> simp [tick,last_,bind,Except.bind,pure,Except.pure] at run
    · cases run; exact ⟨⟨well,last_⟩,rfl⟩
    · have low : s.absorb.snd.size ≤ rest.length := by
        simp only [List.length_cons] at enough
        simp [absorb,Std.HashSet.size_erase,Std.HashSet.mem_iff_contains,last_]
        omega
      obtain ⟨compact,eq⟩ := ih well.absorb low run
      exact ⟨compact,eq.trans (absorb_read _ last_)⟩

end Store

end Vive.Core.Reference.OctetLifetime
