-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Paths

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

abbrev Due := String → Nat

abbrev empty : Due := fun _ => 0

def visible (level : Prop) (exit : Exit) := level ∨ exit = .next ∨ exit = .returned

/-- Each use removes one live obligation. Continuing paths account
    for the obligations passed to the next operation. Returns and
    transfers out of the scope must account for all of them. A
    deeper loop can transfer to its own header or exit without
    observing any obligation of the surrounding scope. -/
structure Balanced (level : Prop) (paths : Paths) (before after : Due) : Prop where
  deeper : ¬level → paths ns exit → ns = []
  counts : paths ns e → visible level e → ∀ name,
    before name = ns.count name + if e = .next then after name else 0

theorem Balanced.finish (ok : Balanced level p a b) (agree : continues p → b = c) : Balanced level p a c := by
  refine ⟨ok.deeper,?_⟩
  intro ns e run seen name
  have used := ok.counts run seen name
  by_cases h : e = .next
  · subst e
    rw [agree ⟨ns,run⟩] at used
    exact used
  · simpa only [h,↓reduceIte] using used

theorem Balanced.idle : Balanced level idle a a := by
  refine ⟨fun _ r => r.1.symm,?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  simp

theorem Balanced.exit (checked : visible level e → a = empty) (stop : e ≠ .next) :
    Balanced level (step [] e) a out := by
  refine ⟨fun _ r => r.1.symm,?_⟩
  rintro _ _ ⟨rfl,rfl⟩ seen n
  simp [checked seen,stop]

theorem Balanced.consume (at_ : level) (ok : ∀ n, a n = [name].count n + b n) : Balanced level (take name) a b := by
  refine ⟨fun bad _ => (bad at_).elim,?_⟩
  rintro _ _ ⟨rfl,rfl⟩ _
  exact ok

theorem Balanced.followed (f : Balanced access x a b) (g : Balanced access y b c) :
    Balanced access (followed x y) a c := by
  constructor
  · rintro _ _ no (⟨_,ran⟩ | ⟨_,_,rfl,first,next⟩)
    · exact f.deeper no ran
    · rw [f.deeper no first,g.deeper no next]
      rfl
  · rintro _ _ (⟨no,ran⟩ | ⟨_,_,rfl,first,next⟩) visible_ name
    · simpa only [no,↓reduceIte] using f.counts ran visible_ name
    · have one := f.counts first (.inr (.inl rfl)) name
      have two := g.counts next visible_ name
      simp only [List.count_append,↓reduceIte] at one ⊢
      omega

theorem Balanced.either (x : Balanced level p a b) (y : Balanced level q a b) : Balanced level (either p q) a b where
  deeper no path := path.elim (x.deeper no) (y.deeper no)
  counts path sees := path.elim (fun h => x.counts h sees) (fun h => y.counts h sees)

theorem Balanced.choice (w : ∀ x ∈ paths, Balanced level x a b) : Balanced level (choice paths) a b where
  deeper no path := by obtain ⟨arm,mem,h⟩ := path; exact (w arm mem).deeper no h
  counts path sees := by obtain ⟨arm,mem,h⟩ := path; exact (w arm mem).counts h sees

theorem Balanced.enclosed : Balanced level (enclosed body) empty empty := by
  exact ⟨fun _ h => h.1,fun h _ name => by simp [h.1]⟩

private theorem loop_uses (test : Balanced False x before mid) (body : Balanced False y mid after)
    (path : Loop x y ns e) : ns = [] ∧ (e = .next ∨ before = empty) := by
  have both := test.followed body
  induction path with
  | exit r => exact ⟨test.deeper id r,.inl rfl⟩
  | finish r =>
    have none := both.deeper id r
    refine ⟨none,.inr ?_⟩
    funext name
    simpa [none] using both.counts r (.inr (.inr rfl)) name
  | break_ r => exact ⟨both.deeper id r,.inl rfl⟩
  | more r _ _ ih => simp only [both.deeper id r,List.nil_append]; exact ih

theorem Balanced.repeat (test : Balanced False x before mid) (body : Balanced False y mid after) :
    Balanced level (Loop x y) before before := by
  refine ⟨fun _ h => (loop_uses test body h).1,?_⟩
  intro ns e path _ name
  obtain ⟨none,ok | ok⟩ := loop_uses test body path <;> simp [none,ok]

end ViveProofs.Scheduling.Scope.Usage
