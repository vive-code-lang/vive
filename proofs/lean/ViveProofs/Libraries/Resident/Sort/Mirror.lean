-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer
import ViveProofs.Libraries.IndexedSort.Keys.Slots
import ViveProofs.Libraries.IndexedSort.Workers.Direction
import ViveProofs.Libraries.Resident.Swap
import ViveProofs.Libraries.Resident.Stable.Model.Reflect

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Mirror

def index (n i : Nat) := if i < n then n-1-i else i

def reflected (xs : Sequence α) (n : Nat) : Sequence α := fun i => xs (index n i)

theorem reflection (xs : Sequence α) (n : Nat) : reflected xs n = xs ∘ Stable.reflect 0 n := by
  funext i
  simp [reflected,index,Stable.reflect]

theorem edits (same : ys = reflected xs n) : Edits 0 n xs ys := by
  rw [same,reflection]
  exact Stable.Reflect.edits xs 0 n

theorem moves (xs : Sequence α) (n : Nat) : Moves n xs (reflected xs n) := (edits rfl).moves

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

theorem range (valid : Window.Valid w xs) (low : lo ≤ hi) (high : hi ≤ w.n) :
    ∃ ys, IndexedBuffer.reverseRange xs (w.start+lo) (hi-lo) = some ys ∧ w.Valid ys ∧
      w.read ys = w.read xs ∘ Stable.reflect lo hi := by
  let ys := (fold xs.toList (w.start+lo) (hi-lo)).toArray
  have fits : (w.start+lo)+(hi-lo) ≤ xs.size := by
    have : w.start+w.n ≤ xs.size := valid.fits
    omega
  have ok : IndexedBuffer.reverseRange xs (w.start+lo) (hi-lo) = some ys := IndexedBuffer.reverseRange_ok fits
  have earlier (i : Nat) (before : i < w.start+lo) : contents ys i = contents xs i := by
    have same := prefix_ (xs := xs.toList) fits before
    simpa [contents,ys] using congrArg (fun x => x.getD default) same
  have order : w.read ys = w.read xs ∘ Stable.reflect lo hi := by
    funext i
    change contents ys (i+w.start) = contents xs (Stable.reflect lo hi i+w.start)
    by_cases prev : i < lo
    · rw [Stable.Reflect.outside (by unfold Within; omega)]
      exact earlier _ (by omega)
    have point := suffix (xs := xs.toList) fits (i-lo)
    have shifted : index (hi-lo) (i-lo) + (w.start+lo) = Stable.reflect lo hi i+w.start := by
      simp only [index,Stable.reflect]; repeat' first | omega | split
    rw [shifted,show i-lo+(w.start+lo)=i+w.start by omega] at point
    simpa [contents,ys] using congrArg (fun x => x.getD default) point
  refine ⟨ys,ok,⟨(IndexedBuffer.reverseRange_perm ok).length_eq.trans valid.size,?_,?_⟩,order⟩
  · intro i before
    rw [earlier i (by omega),valid.before i before]
  · intro i below
    rw [order]
    exact valid.members _ (by unfold Stable.reflect; split <;> omega)

theorem reverse (valid : Window.Valid w xs) :
    ∃ ys, IndexedBuffer.reverseRange xs w.start w.n = some ys ∧ w.Valid ys ∧
      w.read ys = reflected (w.read xs) w.n := by
  simpa [reflection] using range valid (Nat.zero_le w.n) (Nat.le_refl w.n)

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
  simpa only [packed_set] using effect

end Mirror

end ViveProofs.Libraries.Resident
