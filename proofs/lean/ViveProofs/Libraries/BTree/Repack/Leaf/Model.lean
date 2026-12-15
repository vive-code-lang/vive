-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Built

namespace ViveProofs.Libraries.BTree.Repack.Leaf

open Resident.Stable (Indices)

def entries (s : Store) (a lo : Nat) (w : Indices) : Nat → Indices
  | 0 => w
  | j+1 => entries s a lo (w.write (a+(j+1)) (s.slot (lo+j))) j

theorem same (s : Store) (a lo : Nat) (w : Indices) (n : Nat) :
    (entries s a lo w n).id_ = w.id_ ∧ (entries s a lo w n).size = w.size := by
  induction n generalizing w with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [entries]
    exact ⟨(ih _).1,(ih _).2.trans Indices.size_write⟩

theorem outside (s : Store) (a lo : Nat) (w : Indices) (other : j ≤ a ∨ a+n < j) :
    (entries s a lo w n).map j = w.map j := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [entries,ih _ (by omega),w.kept (show a+(n+1) ≠ j by omega)]

theorem here (s : Store) (w : Indices) (room : a+n < w.size) (last : lo+n ≤ s.n) (small : j < n) :
    (entries s a lo w n).map (a+1+j) = s.slot (lo+j) := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    rw [entries]
    by_cases eq : j = n
    · subst j
      rw [outside _ _ _ _ (by omega),show a+1+n = a+(n+1) by omega]
      exact w.at_write room (s.slot_fit (by omega))
    exact ih _ (by rw [Indices.size_write];omega) (by omega) (by omega)

def header (w : Indices) (a n : Nat) := (w.write a n).write (a+10) 0
def result (s : Store) (w : Indices) (a lo n : Nat) := entries s a lo (header w a n) n

theorem built (s : Store) (w : Indices) (sp : Space w a top n) (ok : Size a 0 n) (last : lo+n ≤ s.n) :
    Built s w a top lo n 0 (result s w a lo n) top := by
  let init := header w a n
  let out := result s w a lo n
  have low := sp.base
  have high := sp.full
  have width : n ≤ 9 := by have := ok.high; omega
  have initSize : init.size = w.size := by simp [init,header]
  have count : out.map a = n := by
    unfold out result header
    rw [outside _ _ _ _ (by omega),Indices.kept _ (show a+10 ≠ a by omega)]
    exact w.at_write (by omega) (by have := s.fit; omega)
  have leaf : out.map (a+10) = 0 := by
    unfold out result header
    rw [outside _ _ _ _ (by omega)]
    exact Indices.at_write _ (by rw [Indices.size_write];omega) (by decide)
  have pair := same s a lo init n
  have outSize : out.size = w.size := pair.2.trans initSize
  refine ⟨pair.1,outSize,by omega,by omega,rfl,?_,?_,?_⟩
  · intro i miss
    unfold area at miss
    unfold result header
    rw [outside _ _ _ _ (by omega),Indices.kept _ (show a+10 ≠ i by omega),Indices.kept _ (show a ≠ i by omega)]
  · intro child; exact count.symm ▸ ok.filled child
  intro v view
  let x : Node v a lo (lo+n) :=
    { range := by omega
      last := by rw [view.data]; exact last
      addr_ := by omega
      size := by rw [view.size,outSize]; exact high
      count := n
      width := width
      header := (view.root (i:=a) (by omega) (by omega)).trans count
      rank := fun i => lo+i
      inside := by intro i lt; omega
      ordered := by intro i j lt _; omega
      binding := by
        intro i lt
        rw [view.root (by omega) (by omega),view.data]
        exact here s init (by omega) last lt }
  refine Tree.leaf x ((view.root (i:=a+10) (by omega) (by omega)).trans leaf) ?_
  intro i lt
  change i ≤ n at lt
  change (if i=0 then lo else lo+(i-1)+1) = if i<n then lo+i else lo+n
  split <;> split <;> omega

end ViveProofs.Libraries.BTree.Repack.Leaf
