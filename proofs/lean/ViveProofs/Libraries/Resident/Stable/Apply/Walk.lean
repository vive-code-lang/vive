-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Loop
import ViveProofs.Libraries.Resident.Stable.Apply.Turn

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

variable {p : Checked} {q : CheckedProc} (c : Certificate p q) {w : Window} {id_ : Nat}
  {pol : RunPolicy} {m : Memory} {goal : Sequence Value}

include c

private def implementation (w : Window) (pol : RunPolicy) (m : Memory) (id_ : Nat) : Loop p pol m w where
  target := fun ys xs => args w ys id_ xs
  frame := fun ys xs first stage => stage.frame q w ys id_ xs first
  fee := 12
  positive := by decide
  finish := finish c
  begin_ h := begin_ c h
  close low fit end_ := close c low fit end_
  turn h size a b first_ diff := turn c h size a b first_ diff

theorem walk (stage : Stage) (first : Nat) (ys : Storage) (xs : Table) (valid : w.Valid ys)
    (length_ : w.n ≤ xs.size) (h : stage.invariant w goal ys xs first) :
    Done p pol m (stage.cost w.n first xs) (stage.frame q w ys id_ xs first) w goal ys id_ xs :=
  (implementation c w pol m id_).walk stage first ys xs valid length_ h

/-- Every valid plan is applied within 4 + 19n Reference instructions.
    The plan becomes identity and the complete residents have the requested order. -/
theorem worker (ys : Storage) (xs : Table) (valid : w.Valid ys) (size : w.n ≤ xs.size)
    (plan : Plan w.n (index xs)) : Done p pol m (4 + 19*w.n) (Machine.frame q (args w ys id_ xs))
      w (w.read ys ∘ index xs) ys id_ xs :=
  (implementation c w pol m id_).run (enter c) valid size plan

end Apply

end ViveProofs.Libraries.Resident.Stable
