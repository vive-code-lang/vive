-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer
import ViveProofs.Libraries.IndexedSort.Keys.Slots
import ViveProofs.Libraries.Resident.Swap
import ViveProofs.Libraries.IndexedSort.Workers.Reverse

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Mirror

def index (n i : Nat) := if i < n then n-1-i else i

def reflected (xs : Sequence α) (n : Nat) : Sequence α := fun i => xs (index n i)

private theorem expand (h : IndexedSort.Reverse.Progress xs ys n k) :
    ∃ zs, Moves n ys zs ∧ ∀ i, i < n → zs i = xs (n-1-i) := by
  by_cases next : k < n/2
  · obtain ⟨zs,p,done⟩ := expand (h.step next)
    exact ⟨zs,.next (by omega) (by omega) p,done⟩
  · exact ⟨ys,.same,fun _ inside => h.finished (by omega) inside⟩
termination_by n/2-k

theorem moves (xs : Sequence α) (n : Nat) : Moves n xs (reflected xs n) := by
  obtain ⟨zs,p,done⟩ := expand (IndexedSort.Reverse.Progress.begin (xs := xs) (n := n))
  have mirror : reflected xs n = zs := by
    funext i
    by_cases inside : i < n
    · simp [reflected,index,inside,done i inside]
    · simp [reflected,index,inside,p.outside (i := i) (by omega)]
  rwa [mirror]

private theorem editsOfMoves (h : Moves n xs ys) : Edits 0 n xs ys := by
  induction h with
  | same => exact .same
  | next x y _ ih => exact .next ⟨Nat.zero_le _,x⟩ ⟨Nat.zero_le _,y⟩ ih

theorem edits (same : ys = reflected xs n) : Edits 0 n xs ys := by
  rw [same]
  exact editsOfMoves (moves xs n)

theorem sorted (down : Sorted o.flip xs n) : Sorted o (reflected xs n) n := by
  intro i j le high
  simp only [reflected,index,high,show i < n by omega,↓reduceIte]
  exact down _ _ (by omega) (by omega)

private def fold (xs : List α) (start n : Nat) :=
  xs.take start ++ ((xs.drop start).take n).reverse ++ (xs.drop start).drop n

private theorem suffix {xs : List α} (fits : start+n ≤ xs.length) (i : Nat) :
    (fold xs start n)[i+start]? = xs[index n i+start]? := by
  have len : ((xs.drop start).take n).length = n := by simp; omega
  have pre : (xs.take start).length = start := by simp; omega
  simp only [fold,List.append_assoc,List.getElem?_append,pre,List.length_reverse,len]
  by_cases low : i < n
  · simp [show ¬i+start < start by omega,low,index,List.getElem?_reverse,len]
    simpa only [Nat.add_comm (n-1-i) start] using (getElem?_pos xs (start+(n-1-i)) (by omega)).symm
  · simp [show ¬i+start < start by omega,low,index]
    rw [show start+n+(i-n)=i+start by omega]

private theorem prefix_ {xs : List α} (fits : start+n ≤ xs.length) (low : i < start) :
    (fold xs start n)[i]? = xs[i]? := by
  have size : (xs.take start).length = start := by simp; omega
  simp [fold,List.append_assoc,List.getElem?_append,size,low]

theorem reverse (valid : Window.Valid w xs) :
    ∃ ys, IndexedBuffer.reverseRange xs w.start w.n = some ys ∧ w.Valid ys ∧
      w.read ys = reflected (w.read xs) w.n := by
  let ys := (fold xs.toList w.start w.n).toArray
  have fits : w.start+w.n ≤ xs.size := valid.fits
  have ok : IndexedBuffer.reverseRange xs w.start w.n = some ys := IndexedBuffer.reverseRange_ok fits
  have result_ : w.read ys = reflected (w.read xs) w.n := by
    funext i
    have point := suffix (xs := xs.toList) fits i
    simpa [Window.read,shift,contents,ys,reflected] using congrArg (fun x => x.getD default) point
  refine ⟨ys,ok,⟨?_,?_,?_⟩,result_⟩
  · exact (IndexedBuffer.reverseRange_perm ok).length_eq.trans valid.size
  · intro i earlier
    rw [valid.before i earlier]
    have same := prefix_ (xs := xs.toList) fits earlier
    simpa [contents,ys] using congrArg (fun x => x.getD default) same.symm
  · intro i low
    rw [result_]
    exact valid.members _ (by unfold index; split <;> omega)

theorem step (site : q.code[pc]? = some (.step (.reverseRange 0 (.reg 1) (.reg 2)) y z))
    (valid : Window.Valid w xs) (root_ : liveAt (packed n s) 0 = .ok (.buffer w.cap xs))
    (start : readArg (packed n s) (.reg 1) = .ok w.first) (len : readArg (packed n s) (.reg 2) = .ok w.n.toUInt64)
    (more : ∀ ys, w.Valid ys → w.read ys = reflected (w.read xs) w.n → At p pol q n y m (Bank.set s 0 (w.root ys)) P) :
    At p pol q n pc m s P := by
  obtain ⟨ys,action,live,rev⟩ := reverse valid
  have effect := reverseRange_at (policy := pol) (mem := m) root_ start len
  simp only [UInt64.toNat_ofNat_of_lt' w.sized] at effect
  change IndexedBuffer.reverseRange xs w.first.toNat w.n = some ys at action
  rw [action] at effect
  refine At.advance site (ok := true) ?_ (more ys live rev)
  simpa only [Keys.packed_set] using effect

end Mirror

end ViveProofs.Libraries.Resident
