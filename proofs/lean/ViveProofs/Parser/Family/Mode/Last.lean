-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! The last occurrence of a directive in row-major order. The
    result identifies the index in the selection table and the
    index in the body copied for that selection. -/
namespace ViveProofs.Parser.Family
namespace Mode

private def Last (xs : Array α) (f : α → Option β) (v : β) :=
  ∃ i, ∃ hi : i < xs.size, f xs[i] = some v ∧ ∀ j, (hj : j < xs.size) → i < j → f xs[j] = none

private theorem last_push {f : α → Option β} {xs : Array α} :
    Last (xs.push x) f value ↔ f x = some value ∨ (Last xs f value ∧ f x = none) := by
  constructor
  · rintro ⟨i,hi,hit,tail⟩
    rw [Array.size_push] at hi
    by_cases eq : i = xs.size
    · subst i; exact .inl (by simpa using hit)
    · have live : i < xs.size := by omega
      have last_ := tail xs.size (by simp) live
      refine .inr ⟨⟨i,live,?_,?_⟩,by simpa using last_⟩
      · simpa [Array.getElem_push_lt live] using hit
      · intro j hj gt
        have := tail j (by simp; omega) gt
        simpa [Array.getElem_push_lt hj] using this
  · rintro (hit | ⟨⟨i,hi,hit,tail⟩,miss⟩)
    · refine ⟨xs.size,by simp,by simp [hit],?_⟩
      intro j hj gt; rw [Array.size_push] at hj; omega
    · refine ⟨i,by simp; omega,by simp [Array.getElem_push_lt hi,hit],?_⟩
      intro j hj gt
      rw [Array.size_push] at hj
      by_cases eq : j = xs.size
      · subst j; simpa
      · have live : j < xs.size := by omega
        rw [Array.getElem_push_lt live]
        exact tail j live gt

private theorem found {f : α → Option β} {xs : Array α} : xs.findSomeRev? f = some v ↔ Last xs f v := by
  by_cases empty : xs = #[]
  · simp [Last,empty]
  obtain ⟨ys,x,eq⟩ := Array.exists_push_of_ne_empty empty
  have ih := found (xs:=ys) (f:=f) (v:=v)
  rw [eq,last_push,←ih]
  cases h : f x with
  | none => rw [Array.findSomeRev?_push_of_isNone (by simp [h])]; simp
  | some _ => rw [Array.findSomeRev?_push_of_isSome (by simp [h])]; simp [h]
termination_by xs.size
decreasing_by rw [eq,Array.size_push]; omega

private theorem missing {f : α → Option β} {xs : Array α} :
    xs.findSomeRev? f = none ↔ ∀ i, (h : i < xs.size) → f xs[i] = none := by
  rw [Array.findSomeRev?_eq_findSome?_reverse,Array.findSome?_eq_none_iff]
  simp only [Array.mem_reverse]
  constructor
  · intro all i h; exact all _ (Array.getElem_mem h)
  · intro all x hit
    obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp hit
    exact all i h

def Later (i j k l : Nat) := i < k ∨ (i = k ∧ j < l)

def LastPair (xs : Array α) (ys : Array β) (accept : α → β → γ → Prop) (v : γ) :=
  ∃ i j, ∃ (hi : i < xs.size) (hj : j < ys.size), accept xs[i] ys[j] v ∧
    ∀ k l, (hk : k < xs.size) → (hl : l < ys.size) → Later i j k l → ∀ w, ¬accept xs[k] ys[l] w

theorem lastPair_iff {xs : Array α} {ys : Array β} {f : α → β → Option γ}
    (eq : ∀ x y v, f x y = some v ↔ accept x y v) :
    xs.findSomeRev? (fun x => ys.findSomeRev? (f x)) = some v ↔ LastPair xs ys accept v := by
  rw [found]
  constructor
  · rintro ⟨i,hi,row,rest⟩
    obtain ⟨j,hj,value,tail⟩ := found.mp row
    refine ⟨i,j,hi,hj,(eq ..).mp value,?_⟩
    intro k l hk hl later w item
    have hit := (eq ..).mpr item
    rcases later with copy | ⟨rfl,line⟩
    · rw [missing.mp (rest k hk copy) l hl] at hit; cases hit
    · rw [tail l hl line] at hit; cases hit
  · rintro ⟨i,j,hi,hj,value,rest⟩
    have no k l (hk : k < xs.size) (hl : l < ys.size) (later : Later i j k l) : f xs[k] ys[l] = none := by
      cases h : f xs[k] ys[l] with
      | none => rfl
      | some w => exact (rest k l hk hl later w ((eq ..).mp h)).elim
    exact ⟨i,hi,found.mpr ⟨j,hj,(eq ..).mpr value,fun l hl lt => no i l hi hl (.inr ⟨rfl,lt⟩)⟩,
      fun k hk lt => missing.mpr (fun l hl => no k l hk hl (.inl lt))⟩

end Mode

end ViveProofs.Parser.Family
