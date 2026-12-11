-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import ViveProofs.Libraries.IndexedSort.Execution
import ViveProofs.Libraries.Resident.Window
import ViveProofs.Libraries.Resident.Fuel

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Window

private theorem contents_swap (hi : i < xs.size) (hj : j < xs.size) :
    contents (xs.swap i j) = IndexedSort.swap (contents xs) i j := by
  funext k
  by_cases a : i = k
  · subst k
    by_cases eq : i = j
    · subst j; simp [contents,hi]
    · simp [contents,hi,hj,Ne.symm eq]
  by_cases b : j = k
  · subst k; simp [contents,hi,hj]
  rw [swap_away (Ne.symm a) (Ne.symm b)]
  simp [contents,Array.getElem?_swap,a,b]

theorem swap (w : Window) (xs : Storage) (valid : w.Valid xs) (left : i < w.n) (right : j < w.n) :
    ∃ ys, IndexedBuffer.swap xs (w.first+i.toUInt64).toNat (w.first+j.toUInt64).toNat = some ys ∧
      w.Valid ys ∧ w.read ys = IndexedSort.swap (w.read xs) i j := by
  have a : i+w.start < xs.size := by rw [Nat.add_comm]; exact valid.holds left
  have b : j+w.start < xs.size := by rw [Nat.add_comm]; exact valid.holds right
  let ys := xs.swap (i+w.start) (j+w.start)
  have keys : contents ys = IndexedSort.swap (contents xs) (i+w.start) (j+w.start) := contents_swap a b
  have changed : w.read ys = IndexedSort.swap (w.read xs) i j := by
    unfold read
    rw [keys,shift_swap]
  refine ⟨ys,?_,⟨by simpa [ys] using valid.size,?_,?_⟩,changed⟩
  · rw [w.index left,w.index right,Nat.add_comm w.start i,Nat.add_comm w.start j]
    simp [IndexedBuffer.swap,ys,a,b]
  · intro k low
    rw [keys,swap_away (by omega) (by omega)]
    exact valid.before k low
  · intro k low
    rw [changed]
    exact valid.members _ (exchange_inside left right low)

def args (w : Window) (xs : Storage) : Slots := #[w.root xs,word w.first,reg w.n]
def bank (w : Window) (xs : Storage) (s : Bank) := ((s.set 0 (w.root xs)).put 1 w.first).set 2 (reg w.n)
def swapArgs (w : Window) (xs : Storage) (i j : Nat) : Slots := w.args xs ++ #[reg i,reg j]

end Window

namespace Exchange

def code : List Instr :=
  [.step (.cmp .lt (.reg 3) (.reg 2)) 1 6,
   .step (.cmp .lt (.reg 4) (.reg 2)) 2 6,
   .step (.bin .add 5 (.reg 1) (.reg 3)) 3 3,
   .step (.bin .add 6 (.reg 1) (.reg 4)) 4 4,
   .step (.swap 0 (.reg 5) (.reg 6)) 5 6,
   .ret true,
   .ret false]

def Worker (p : Checked) (q : CheckedProc) (w : Window) :=
  ∀ pol m xs, w.Valid xs → ∀ i j, i < w.n → j < w.n →
    ∃ fuel ys, Returns p pol fuel (Machine.frame q (w.swapArgs xs i j)) m true (w.swapArgs ys i j) m ∧
      w.Valid ys ∧ w.read ys = swap (w.read xs) i j

theorem six {w : Window} (body : Body q code 2) (current : w.Valid xs) (left : i < w.n) (right : j < w.n) :
    ∃ ys, Returns p pol 6 (Machine.frame q (w.swapArgs xs i j)) m true (w.swapArgs ys i j) m ∧
      w.Valid ys ∧ w.read ys = swap (w.read xs) i j := by
  obtain ⟨ys,swap_,valid,changed⟩ := w.swap xs current left right
  refine ⟨ys,?_,valid,changed⟩
  let s := w.swapArgs xs i j ++ #[none,none]
  let u := w.first + i.toUInt64
  let v := w.first + j.toUInt64
  let mid := s.set! 5 (word u)
  let t := mid.set! 6 (word v)
  simp only [Machine.frame,entry_vacant_locals body.vacant]
  change Returns p pol 6 ⟨q,0,s⟩ m true _ _
  have hi : IR.Cmp.lt.eval i.toUInt64 w.n.toUInt64 = true := by rw [cmp_lt (Nat.lt_trans left w.sized) w.sized]; simp [left]
  have hj : IR.Cmp.lt.eval j.toUInt64 w.n.toUInt64 = true := by rw [cmp_lt (Nat.lt_trans right w.sized) w.sized]; simp [right]
  refine Fuel.test (body.site 0) rfl rfl hi ?_
  refine Fuel.test (body.site 1) rfl rfl hj ?_
  refine Fuel.next (body.site 2) (ok := true) (t := mid) rfl ?_
  refine Fuel.next (body.site 3) (ok := true) (t := t) rfl ?_
  have step_ := swap_buffer_at (policy := pol) (mem := m) (slots := t)
    (buf := 0) (cap := w.cap) (cells := xs) (left := .reg 5) (right := .reg 6) (i := u) (j := v) rfl rfl rfl
  rw [swap_] at step_
  refine Fuel.next (body.site 4) (ok := true) (t := t.set! 0 (w.root ys)) step_ ?_
  exact Fuel.finish (body.site 5) rfl

theorem worker (body : Body q code 2) : Worker p q w := by
  intro pol m xs valid i j left right
  exact ⟨6,six body valid left right⟩

end Exchange

end ViveProofs.Libraries.Resident
