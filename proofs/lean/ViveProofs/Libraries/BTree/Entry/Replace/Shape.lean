-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Tree

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Replace

def updated (s : Store) (i : Nat) (live : i < s.n) (val : Value) : Store :=
  { s with
    value := fun k => if i=k then val else s.value k
    cells := s.cells.set! (s.slot i) (some (.record [s.key i,val]))
    width := by simp [s.width]
    length := by simp [s.length]
    resident := by
      intro k h
      by_cases eq : i=k
      · subst k; simp [s.inside live]
      · have ne : s.slot i ≠ s.slot k := fun x=>eq (s.unique _ _ live h x)
        simp [eq,ne,s.resident k h]
    complete := by
      intro slot hit
      by_cases eq : s.slot i=slot
      · exact ⟨i,live,eq⟩
      · exact s.complete slot (by simpa [eq] using hit) }

def tree (v : Arena) (i : Nat) (ok : i<v.n) (val : Value) := {v with toStore := updated v.toStore i ok val}

variable {v : Arena} (live : i<v.n) (value : Value)

def node (old : Node v a lo hi) : Node (tree v i live value) a lo hi :=
  ⟨old.range,old.last,old.addr_,old.size,old.count,old.width,old.header,old.rank,old.inside,old.ordered,old.binding⟩

theorem structure_ (h : Tree v a l r z) : Tree (tree v i live value) a l r z := by
  induction h with
  | leaf t marker empty => exact .leaf (node live value t) marker empty
  | branch t pos kids _ ih => exact .branch (node live value t) pos kids ih

theorem valid (h : Valid v) : Valid (tree v i live value) := by
  rcases h with h|⟨_,h⟩
  · exact .inl h
  · exact .inr ⟨_,structure_ live value h⟩

theorem at_ (k : Nat) : (tree v i live value).pair k = if i=k then .record [v.key k,value] else v.pair k := by
  by_cases eq : i=k <;> simp [eq,tree,updated,Store.pair]

end Replace

end Entry

end ViveProofs.Libraries.BTree
