-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Tree
import ViveProofs.Libraries.BTree.Model.Cut

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Query

variable {v : Arena} (q : Query v)

/-- A saved candidate is the first rank beyond the current subtree
    in the requested direction. -/
def neighbor (lo hi : Nat) : Option Nat :=
  if q.reverse = 0 then (if hi < v.n then some hi else none)
  else if lo = 0 then none else some (lo-1)

def answer (k : Nat) := q.neighbor k k

def points (lo hi saved : Nat) :=
  match q.neighbor lo hi with
  | none => saved = 0
  | some i => v.Points saved i

theorem initial : q.points 0 v.n 0 := by simp [points,neighbor]

def eligible (i : Nat) := if q.reverse = 0 then ¬q.left i else q.left i

def Closest (i : Nat) := i < v.n ∧ q.eligible i ∧ ∀ j, j < v.n → q.eligible j →
  if q.reverse = 0 then i ≤ j else j ≤ i

variable {q}

theorem Cut.closest (h : q.Cut k) : q.answer k = some i ↔ q.Closest i := by
  have bound := h.1
  have agree (j) (lt : j < v.n) : q.eligible j ↔ (if q.reverse = 0 then k ≤ j else j < k) := by
    unfold eligible
    rw [←h.2 j lt]
    split <;> omega
  unfold answer neighbor
  by_cases forward : q.reverse = 0
  · simp only [forward,↓reduceIte] at agree ⊢
    constructor
    · split
      · rename_i lt
        intro eq
        have same := Option.some.inj eq
        subst i
        exact ⟨lt,(agree _ lt).2 (Nat.le_refl _),fun j ok yes => by simpa [forward] using (agree _ ok).1 yes⟩
      · intro e; cases e
    · rintro ⟨lt,yes,near⟩
      have le := (agree _ lt).mp yes
      have low : k < v.n := by omega
      have eq := near k low ((agree _ low).2 (Nat.le_refl _))
      simp only [forward,↓reduceIte] at eq
      rw [if_pos low,show i = k by omega]
  · simp only [forward,↓reduceIte] at agree ⊢
    constructor
    · split
      · intro e; cases e
      · rename_i nz
        intro eq
        have same := Option.some.inj eq
        subst i
        refine ⟨by omega,(agree _ (by omega)).2 (by omega),fun j ok yes => ?_⟩
        have := (agree _ ok).1 yes
        simp only [forward,↓reduceIte]
        omega
    · rintro ⟨lt,yes,near⟩
      have le := (agree _ lt).mp yes
      have low : k-1 < v.n := by omega
      have eq := near (k-1) low ((agree _ low).2 (by omega))
      simp only [forward,↓reduceIte] at eq
      rw [if_neg (show k ≠ 0 by omega),show i = k-1 by omega]

theorem Cut.inclusive (h : q.Cut k) (inside : i < v.n) (eq : v.Tied q.needle i) (allow_ : q.exclusive = 0) :
    q.answer k = some i := by
  rw [h.tie inside eq]
  by_cases rev : q.reverse = 0 <;> simp [neighbor,answer,equalLeft,rev,allow_,inside]

end Query

namespace Node

variable (x : Node v addr lo hi)

theorem next_bound (i : Nat) : x.left (i+1) = x.rank i+1 := by simp [left]

theorem moveRight (seen : x.rank i < k) : x.left (i+1) ≤ k := by rw [x.next_bound i]; exact seen
theorem stayLeft (at_ : i < x.count) (b : k ≤ x.rank i) : k ≤ x.right i := by simp [right,at_,b]

abbrev inside_ (i k : Nat) := x.left i ≤ k ∧ k ≤ x.right i

theorem equalNext (at_ : i < x.count) : x.inside_ (i+1) (x.rank i+1) := by
  rw [←x.next_bound i]
  exact ⟨Nat.le_refl _,(x.between at_).2.1⟩

theorem equalHere (at_ : i < x.count) : x.inside_ i (x.rank i) := by
  have eq : x.right i = x.rank i := by simp [right,at_]
  rw [←eq]
  exact ⟨(x.between (Nat.le_of_lt at_)).2.1,Nat.le_refl _⟩

variable {q : Query v}

theorem forward (no : q.reverse = 0) (more : i < x.count) : q.points (x.left i) (x.right i) (addr+1+i) := by
  have yes := x.following more
  simpa [Query.points,Query.neighbor,no,yes.rank] using yes

theorem past (no : q.reverse = 0) (done : ¬i < x.count) (h : q.points lo hi saved) : q.points (x.left i) (x.right i) saved := by
  simpa [Query.points,Query.neighbor,right,done,no] using h

theorem backward (rev : q.reverse ≠ 0) (low : 0 < i) (more : i ≤ x.count) : q.points (x.left i) (x.right i) (addr+i) := by
  have pos : x.left i ≠ 0 := by simp [left,show i ≠ 0 by omega]
  simpa [Query.points,Query.neighbor,rev,pos] using x.previous low more

theorem first (rev : q.reverse ≠ 0) (h : q.points lo hi saved) : q.points (x.left 0) (x.right 0) saved := by
  simpa [Query.points,Query.neighbor,left,rev] using h

end Node

end ViveProofs.Libraries.BTree
