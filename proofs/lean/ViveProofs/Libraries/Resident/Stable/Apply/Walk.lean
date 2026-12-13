-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Loop
import ViveProofs.Libraries.Resident.Stable.Apply.Turn

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

variable {p : Checked} {q : CheckedProc} {w : Window} {id_ : Nat}
  {pol : RunPolicy} {m : Memory} {goal : Sequence Value}

private def implementation (w : Window) (e : Option (SwapWorker p)) (c : Body q (code (exchangeName e)) 3)
    (start : e = none → w.first = 0) (pol : RunPolicy) (m : Memory) (id_ : Nat) : Loop p pol m w where
  target := fun ys xs => args w ys id_ xs (bounded e)
  frame := fun ys xs first stage => stage.frame q w ys id_ xs first (bounded e)
  fee := exchangeCost e + 5
  positive := by omega
  finish := finish c
  begin_ h := begin_ c h
  close low fit end_ := close c low fit end_
  turn h size a b first_ diff := turn c start h size a b first_ diff

theorem run (e : Option (SwapWorker p)) (c : Body q (code (exchangeName e)) 3) (start : e = none → w.first = 0)
    (valid : w.Valid ys) (size : w.n ≤ xs.size) (plan : Plan w.n (index xs)) :
    Finished p pol m (3 + (7+(exchangeCost e+5))*w.n) (Machine.frame q (args w ys id_ xs (bounded e)))
      w (w.read ys ∘ index xs) ys (fun zs ts => args w zs id_ ts (bounded e)) xs :=
  (implementation w e c start pol m id_).run (enter c) valid size plan

variable (c : Certificate p q)
include c

theorem walk (stage : Stage) (first : Nat) (ys : Storage) (xs : Table) (valid : w.Valid ys)
    (length_ : w.n ≤ xs.size) (h : stage.invariant w goal ys xs first) :
    Done p pol m (stage.cost w.n first xs) (stage.frame q w ys id_ xs first) w goal ys id_ xs :=
  (implementation w (some c.exchange) c.body (by simp) pol m id_).walk stage first ys xs valid length_ h

/-- Every valid plan is applied within 3 + 19n Reference instructions.
    The plan becomes identity and the complete residents have the requested order. -/
theorem worker (ys : Storage) (xs : Table) (valid : w.Valid ys) (size : w.n ≤ xs.size)
    (plan : Plan w.n (index xs)) : Done p pol m (3 + 19*w.n) (Machine.frame q (args w ys id_ xs))
      w (w.read ys ∘ index xs) ys id_ xs :=
  run (some c.exchange) c.body (by simp) valid size plan

end Apply

end ViveProofs.Libraries.Resident.Stable
