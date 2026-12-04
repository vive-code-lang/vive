-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Steps
import Vive.Core.Reference.ReturnInventory

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

private theorem returned (w : Window) (data values : Storage) (id_ : Nat) (xs : Table) (first i j : Nat) :
    restoreArgs (moveArgs (regs w data id_ xs first (reg i) (reg j)) [0,1,2,6,7]) [0,1,2,6,7]
        (w.swapArgs values i j) = regs w values id_ xs first (reg i) (reg j) := by
  rw [ReturnInventory.restore_moved]
  let dest := regs w values id_ xs first (reg i) (reg j)
  let src := regs w data id_ xs first (reg i) (reg j)
  let from_ := w.swapArgs values i j
  change ((((src.set! 0 from_[0]!).set! 1 from_[1]!).set! 2 from_[2]!).set! 6 from_[3]!).set! 7 from_[4]! = dest
  rw [show src.set! 0 from_[0]! = dest by rfl,show dest.set! 1 from_[1]! = dest by rfl,
      show dest.set! 2 from_[2]! = dest by rfl,show dest.set! 6 from_[3]! = dest by rfl,
      show dest.set! 7 from_[4]! = dest by rfl]

variable {p : Checked} {q : CheckedProc} (c : Certificate p q) {w : Window} {id_ : Nat} {xs : Table}
  {pol : RunPolicy} {m : Memory} {data : Storage} {cur last : Option Value} {first i : Nat}

include c

theorem turn (valid : w.Valid data) (size : w.n ≤ xs.size) (a : i < w.n) (b : index xs i < w.n)
    (first_ : first < w.n) (diff : index xs i ≠ first) :
    ∃ data', w.Valid data' ∧ w.read data' = swap (w.read data) i (index xs i) ∧
      Reach p pol m (follow q w data id_ xs first i last)
       (follow q w data' id_ (normalize xs i) first (index xs i) (reg (index xs i))) 12 := by
  obtain ⟨ys,run_,v',g⟩ := Exchange.six (pol := pol) (m := m) c.exchange.cert.down valid a b
  refine ⟨ys,v',g,?_⟩
  intro out n more
  have inside : i < xs.size := Nat.lt_of_lt_of_le a size
  have fit := Nat.lt_trans a w.sized
  have eq : IR.Cmp.eq.eval (index xs i).toUInt64 first.toUInt64 = false := by
    have no : (index xs i).toUInt64 ≠ first.toUInt64 := by
      intro same
      apply diff
      simpa only [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans b w.sized),
        UInt64.toNat_ofNat_of_lt' (Nat.lt_trans first_ w.sized)] using congrArg UInt64.toNat same
    simp [IR.Cmp.eval,no]
  refine choose c inside fit eq (fuel := n+10) ?_
  let r := regs w ys id_ xs first (reg i) (reg (index xs i))
  rw [show n+10 = 6+1+(n+3) by omega]
  refine c.exchange.call (c.body.site 6) rfl run_ (ready := r) (by exact Nat.le_refl 5) (returned ..) ?_
  let s := regs w ys id_ (normalize xs i) first (reg i) (reg (index xs i))
  refine Fuel.next (c.body.site 7) (ok := true) (t := s) ?_ ?_
  · exact storeIndex (id_ := id_) (xs := xs) (j := i) rfl rfl rfl inside fit
  let t := regs w ys id_ (normalize xs i) first (reg (index xs i)) (reg (index xs i))
  refine Fuel.next (c.body.site 8) (ok := true) (t := t) rfl ?_
  exact Fuel.jump (c.body.site 9) more

end Apply

end ViveProofs.Libraries.Resident.Stable
