-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Tree

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Replace

/-- Replacing one key must preserve its position and every other key. -/
structure Keys (s : Store) (i : Nat) where
  key : Sequence Value
  rest : ∀ k, i ≠ k → key k = s.key k
  valid : ∀ k, k < s.n → s.projection.Ready (key k)
  ordered : ∀ j k, j < k → k < s.n → s.order.le (key j) (key k) ∧ ¬s.order.le (key k) (key j)

def Keys.keep (s : Store) (i : Nat) : Keys s i :=
  ⟨s.key,fun _ _ => rfl,s.valid,s.ordered⟩

def Keys.replace (s : Store) (ready : s.projection.Ready x) (eq : s.Tied x i) : Keys s i where
  key k := if i=k then x else s.key k
  rest := by intro k ne; simp [ne]
  valid := by
    intro k in_
    split
    · exact ready
    · exact s.valid _ in_
  ordered := by
    intro j k lt inside
    have old := s.ordered j k lt inside
    by_cases first : i=j
    · subst j
      have ne : i≠k := by omega
      simp only [↓reduceIte,ne]
      exact ⟨s.order.trans eq.2 old.1,fun h => old.2 (s.order.trans h eq.2)⟩
    by_cases last : i=k
    · subst k
      simp only [↓reduceIte,first]
      exact ⟨s.order.trans old.1 eq.1,fun h => old.2 (s.order.trans eq.1 h)⟩
    simpa only [first,last,↓reduceIte] using old

def updated (s : Store) (i : Nat) (live : i < s.n) (val : Value) (ks : Keys s i) : Store :=
  { s with
    key := ks.key
    valid := ks.valid
    ordered := ks.ordered
    value := fun k => if i=k then val else s.value k
    cells := s.cells.set! (s.slot i) (some (.record [ks.key i,val]))
    width := by simp [s.width]
    length := by simp [s.length]
    resident := by
      intro k h
      by_cases eq : i=k
      · subst k; simp [s.inside live]
      · have ne : s.slot i ≠ s.slot k := fun x=>eq (s.unique _ _ live h x)
        simp [eq,ne,s.resident k h,ks.rest k eq]
    complete := by
      intro slot hit
      by_cases eq : s.slot i=slot
      · exact ⟨i,live,eq⟩
      · exact s.complete slot (by simpa [eq] using hit) }

def tree (v : Arena) (i : Nat) (ok : i<v.n) (val : Value) (ks := Keys.keep v.toStore i) :=
  {v with toStore := updated v.toStore i ok val ks}

variable {v : Arena} (live : i<v.n) (value : Value)

def node (old : Node v a lo hi) (ks := Keys.keep v.toStore i) : Node (tree v i live value ks) a lo hi :=
  ⟨old.range,old.last,old.addr_,old.size,old.count,old.width,old.header,old.rank,old.inside,old.ordered,old.binding⟩

theorem structure_ (h : Tree v a l r z) (ks := Keys.keep v.toStore i) : Tree (tree v i live value ks) a l r z := by
  induction h with
  | leaf t marker empty => exact .leaf (node live value t ks) marker empty
  | branch t pos kids _ ih => exact .branch (node live value t ks) pos kids ih

theorem valid (h : Valid v) (ks := Keys.keep v.toStore i) : Valid (tree v i live value ks) := by
  rcases h with h|⟨_,h⟩
  · exact .inl h
  · exact .inr ⟨_,structure_ live value h ks⟩

theorem at_ (k : Nat) (ks := Keys.keep v.toStore i) :
    (tree v i live value ks).pair k = if i=k then .record [ks.key k,value] else v.pair k := by
  by_cases eq : i=k
  · simp [eq,tree,updated,Store.pair]
  · simp [eq,tree,updated,Store.pair,ks.rest k eq]

end Replace

end Entry

end ViveProofs.Libraries.BTree
