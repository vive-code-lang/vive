-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Install.Steps

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Install

open Stable (Table index normalize loadIndex storeIndex)
open Stable.Apply (Reach Loop Finished Stage)

variable {p : Checked} {q : CheckedProc} (c : Certificate q) {w : Window} {id_ : Nat} {xs : Table}
  {pol : RunPolicy} {m : Memory} {data : Storage} {cur last : Option Value} {first i : Nat}

include c

private theorem turn (start : w.first = 0) (valid : w.Valid data) (size : w.n ≤ xs.size) (a : i < w.n) (b : index xs i < w.n)
    (first_ : first < w.n) (diff : index xs i ≠ first) :
    ∃ data', w.Valid data' ∧ w.read data' = swap (w.read data) i (index xs i) ∧
      Reach p pol m (follow q w data id_ xs first i last)
        (follow q w data' id_ (normalize xs i) first (index xs i) (reg (index xs i))) 6 := by
  obtain ⟨ys,moved,v',same⟩ := w.swap data valid a b
  refine ⟨ys,v',same,?_⟩
  intro out n more
  have inside := Nat.lt_of_lt_of_le a size
  have fit := Nat.lt_trans a w.sized
  let src := index xs i
  have eq : IR.Cmp.eq.eval src.toUInt64 first.toUInt64 = false := by
    have no : (index xs i).toUInt64 ≠ first.toUInt64 := by
      intro h
      apply diff
      simpa only [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans b w.sized),
        UInt64.toNat_ofNat_of_lt' (Nat.lt_trans first_ w.sized)] using congrArg UInt64.toNat h
    simp [src,IR.Cmp.eval,no]
  refine choose c inside fit eq (fuel := n+4) ?_
  let s := regs w data id_ xs first (reg i) (reg src)
  have effect := swap_buffer_at (policy := pol) (mem := m) (slots := s) (buf := 0) (cap := w.cap)
    (cells := data) (left := .reg 4) (right := .reg 5) (i := i.toUInt64) (j := src.toUInt64) rfl rfl rfl
  simp only [start,UInt64.zero_add] at moved
  rw [moved] at effect
  refine Fuel.next (c.site 5) (ok := true) (t := regs w ys id_ xs first (reg i) (reg src)) effect ?_
  refine Fuel.next (c.site 6) (ok := true) (t := regs w ys id_ (normalize xs i) first (reg i) (reg src)) ?_ ?_
  · exact storeIndex (id_ := id_) (xs := xs) (j := i) rfl rfl rfl inside fit
  refine Fuel.next (c.site 7) (ok := true) (t := regs w ys id_ (normalize xs i) first (reg src) (reg src)) rfl ?_
  exact Fuel.jump (c.site 8) more

private def implementation (w : Window) (start : w.first = 0) (p : Checked) (pol : RunPolicy) (m : Memory) (id_ : Nat) :
    Loop p pol m w where
  target := fun ys xs => args w ys id_ xs
  frame := fun ys xs first stage => frame q w ys id_ xs first stage
  fee := 6
  positive := by decide
  finish := finish c
  begin_ h := begin_ c h
  close low fit end_ := close c low fit end_
  turn h size a b first_ diff := turn c start h size a b first_ diff

theorem worker (start : w.first = 0) (valid : w.Valid data) (size : w.n ≤ xs.size)
    (plan : Stable.Plan w.n (index xs)) :
    Finished p pol m (3+13*w.n) (Machine.frame q (args w data id_ xs)) w (w.read data ∘ index xs) data
      (fun ys ts => args w ys id_ ts) xs :=
  (implementation c w start p pol m id_).run (enter c) valid size plan

end Install

end ViveProofs.Libraries.Resident.KeySort
