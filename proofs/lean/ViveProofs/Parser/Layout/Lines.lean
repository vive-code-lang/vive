-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical

/-! Maximal runs of tokens on one physical line. The last array
    entry belongs to the terminal marker. A qualified-code lookahead
    recognizes an adjacent colon pair or a compound colon spelling. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout (scan)

/-- The half-open interval [start, stop) is exactly the remaining
    portion of this row, stopping before the end marker. -/
structure Extent (ts : Array Token) (row start stop : Nat) : Prop where
  forward : start ≤ stop
  bound : stop < ts.size
  contains : ∀ i, start ≤ i → i < stop → ts[i]!.line = row
  last : stop + 1 = ts.size ∨ ts[stop]!.line ≠ row

theorem Extent.unique (x : Extent ts row start a) (y : Extent ts row start b) : a = b := by
  have le {a b} (x : Extent ts row start a) (y : Extent ts row start b) : b ≤ a := by
    by_cases h : a < b
    · have last := y.bound
      rcases x.last with end_ | next_
      · omega
      · exact (next_ (y.contains a x.forward h)).elim
    · omega
  exact Nat.le_antisymm (le y x) (le x y)

theorem Extent.progress (x : Extent ts ts[start]!.line start stop) (live : start+1 < ts.size) : start < stop := by
  have order := x.forward
  by_cases same : start = stop
  · subst stop
    rcases x.last with len | next
    · omega
    · contradiction
  · omega

private theorem Extent.first (h : Extent ts row (i+1) j) (here : ts[i]!.line = row) : Extent ts row i j := by
  have tail := h.forward
  refine ⟨by omega,h.bound,?_,h.last⟩
  intro k lo hi
  by_cases eq : k = i
  · simpa [eq]
  · exact h.contains k (by omega) hi

def qualifier (ts : Array Token) (i : Nat) :=
  let word := ts[i]!.text
  if word == ":" then ts[i+1]!.text == ":" else word.contains ':'

def Qualified (ts : Array Token) (lo hi : Nat) := ∃ i, lo ≤ i ∧ i < hi ∧ qualifier ts i

private theorem unmarked : ¬Qualified ts i i := by rintro ⟨_,_,_,_⟩; omega

private theorem start (ok : i+1 ≤ j) : Qualified ts i j ↔ qualifier ts i ∨ Qualified ts (i+1) j := by
  constructor
  · rintro ⟨n,lo,hi,q⟩
    by_cases eq : n = i
    · exact .inl (eq ▸ q)
    · exact .inr ⟨n,by omega,hi,q⟩
  · rintro (q | ⟨n,lo,hi,q⟩)
    · exact ⟨i,Nat.le_refl _,ok,q⟩
    · exact ⟨n,by omega,hi,q⟩

private theorem scan_row (initial : i < ts.size) (h : scan ts line enabled i prev = (stop,hit)) :
    Extent ts line i stop ∧ (hit = true ↔ prev = true ∨ enabled = true ∧ Qualified ts i stop) := by
  rw [scan] at h
  split at h
  · rename_i next
    dsimp only at h
    split at h
    · rename_i same
      obtain ⟨rest,flag⟩ := scan_row next h
      have here : ts[i]!.line = line := by rw [getElem!_pos ts i initial]; exact beq_iff_eq.mp same
      refine ⟨rest.first here,?_⟩
      rw [start rest.forward]
      unfold qualifier
      simp only [getElem!_pos ts i initial,getElem!_pos ts (i+1) next]
      cases prev <;> cases enabled <;> simp_all
    · rename_i different
      cases h
      have ne : ts[i]!.line ≠ line := by rw [getElem!_pos ts i initial]; simpa using different
      exact ⟨⟨Nat.le_refl _,initial,by intros; omega,.inr ne⟩,by simp [unmarked]⟩
  · cases h
    exact ⟨⟨Nat.le_refl _,initial,by intros; omega,.inl (by omega)⟩,by simp [unmarked]⟩
termination_by ts.size-i

theorem scan_iff (initial : i < ts.size) : scan ts line enabled i prev = (stop,hit) ↔
    Extent ts line i stop ∧ (hit = true ↔ prev = true ∨ enabled = true ∧ Qualified ts i stop) := by
  constructor
  · exact scan_row initial
  · rintro ⟨extent,flag⟩
    cases h : scan ts line enabled i prev with
    | mk stop' hit' =>
      obtain ⟨first,mark⟩ := scan_row initial h
      have eq := first.unique extent
      subst stop'
      have same := mark.trans flag.symm
      cases hit <;> cases hit' <;> simp_all

def Line (ts : Array Token) (start stop : Nat) := Extent ts ts[start]!.line start stop

end ViveProofs.Parser.Layout
