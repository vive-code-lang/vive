-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Steps
import Vive.Core.Range.Restoration

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

private theorem returned (w : Window) (data values : Storage) (id_ : Nat) (xs : Table) (first i j : Nat) :
    restoreArgs (regs w data id_ xs first (reg i) (reg j)) [0,1,2,6,7]
        (w.swapArgs values i j) = regs w values id_ xs first (reg i) (reg j) := by
  let dest := regs w values id_ xs first (reg i) (reg j)
  let src := regs w data id_ xs first (reg i) (reg j)
  let from_ := w.swapArgs values i j
  change ((((src.set! 0 from_[0]!).set! 1 from_[1]!).set! 2 from_[2]!).set! 6 from_[3]!).set! 7 from_[4]! = dest
  rw [show src.set! 0 from_[0]! = dest by rfl,show dest.set! 1 from_[1]! = dest by rfl,
      show dest.set! 2 from_[2]! = dest by rfl,show dest.set! 6 from_[3]! = dest by rfl,
      show dest.set! 7 from_[4]! = dest by rfl]

abbrev exchangeName (e : Option (SwapWorker p)) := e.map (·.name)
abbrev bounded (e : Option (SwapWorker p)) := (exchangeName e).isSome
/-- Exchanging two residents takes one direct swap or a call and six worker steps. -/
def exchangeCost (e : Option (SwapWorker p)) := if e.isSome then 7 else 1

variable {p : Checked} {q : CheckedProc} {e : Option (SwapWorker p)}
  (c : Body q (code (exchangeName e)) 3) {w : Window} (start : e = none → w.first = 0)
  {id_ : Nat} {xs : Table} {pol : RunPolicy} {m : Memory} {data : Storage}
  {last : Option Value} {first i j : Nat}

include c start

private theorem exchange (valid : w.Valid data) (a : i < w.n) (b : j < w.n) :
    ∃ ys, w.Valid ys ∧ w.read ys = swap (w.read data) i j ∧
      Reach p pol m ⟨q,5,regs w data id_ xs first (reg i) (reg j) (bounded e)⟩
                    ⟨q,6,regs w ys id_ xs first (reg i) (reg j) (bounded e)⟩ (exchangeCost e) := by
  cases e with
  | none =>
    obtain ⟨ys,moved,ok,same⟩ := w.swap data valid a b
    refine ⟨ys,ok,same,?_⟩
    intro out n more
    let s := regs w data id_ xs first (reg i) (reg j) false
    have effect := swap_buffer_at (policy := pol) (mem := m) (slots := s) (buf := 0) (cap := w.cap)
      (cells := data) (left := .reg 4) (right := .reg 5) (i := i.toUInt64) (j := j.toUInt64) rfl rfl rfl
    simp only [start rfl,UInt64.zero_add] at moved
    rw [moved] at effect
    exact Fuel.next (c.site 5) (ok := true) effect more
  | some swap_ =>
    obtain ⟨ys,run_,ok,same⟩ := Exchange.six (pol := pol) (m := m) swap_.cert.down valid a b
    refine ⟨ys,ok,same,?_⟩
    intro out n more
    rw [show n + exchangeCost (some swap_) = 6+1+n by simp [exchangeCost,Nat.add_comm]]
    exact swap_.call (c.site 5) rfl run_ (by exact Nat.le_refl 5) (returned ..) more

theorem turn (valid : w.Valid data) (size : w.n ≤ xs.size) (a : i < w.n) (b : index xs i < w.n)
    (first_ : first < w.n) (diff : index xs i ≠ first) :
    ∃ ys, w.Valid ys ∧ w.read ys = swap (w.read data) i (index xs i) ∧
      Reach p pol m (follow q w data id_ xs first i last (bounded e))
       (follow q w ys id_ (normalize xs i) first (index xs i) (reg (index xs i)) (bounded e)) (exchangeCost e + 4) := by
  obtain ⟨ys,v',g,moved⟩ := exchange (pol := pol) (m := m) (id_ := id_) (xs := xs) (first := first) c start valid a b
  refine ⟨ys,v',g,?_⟩
  intro out n more
  have inside := Nat.lt_of_lt_of_le a size
  have fit := Nat.lt_trans a w.sized
  have eq : IR.Cmp.eq.eval (index xs i).toUInt64 first.toUInt64 = false := by
    rw [IR.Cmp.eval,beq_eq_false_iff_ne,ne_eq,←UInt64.toNat_inj,
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans b w.sized),UInt64.toNat_ofNat_of_lt' (Nat.lt_trans first_ w.sized)]
    exact diff
  rw [show n+(exchangeCost e+4) = n+2+exchangeCost e+2 by omega]
  refine choose c inside fit eq (moved (fuel := n+2) ?_)
  let s := regs w ys id_ (normalize xs i) first (reg i) (reg (index xs i)) (bounded e)
  let t := regs w ys id_ (normalize xs i) first (reg (index xs i)) (reg (index xs i)) (bounded e)
  simp only [follow,if_neg diff] at more
  cases e <;> (
    refine Fuel.next (c.site 6) (ok := true) (t := s) ?_ ?_
    · exact storeIndex (id_ := id_) (xs := xs) (j := i) rfl rfl rfl inside fit
    exact Fuel.next (c.site 7) (ok := true) (t := t) rfl more)

end Apply

end ViveProofs.Libraries.Resident.Stable
