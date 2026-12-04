-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Install.Code

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Install

open Stable (Table index normalize loadIndex storeIndex)
open Stable.Apply (Reach Loop Finished Stage)

variable {p : Checked} {q : CheckedProc} (c : Certificate q) {w : Window} {id_ : Nat} {xs : Table}
  {pol : RunPolicy} {m : Memory} {data : Storage} {cur last : Option Value} {first i : Nat}

include c

theorem enter : Reach p pol m (Machine.frame q (args w data id_ xs)) (scan q w data id_ xs 0 none none) 1 := by
  intro out n more
  simp only [Machine.frame,entry_vacant_locals c.vacant]
  exact Fuel.next (c.site 0) (ok := true) (t := regs w data id_ xs 0 none none) rfl more

theorem begin_ (active : first < w.n) : Reach p pol m
    (scan q w data id_ xs first cur last) (follow q w data id_ xs first first last) 2 := by
  intro out n more
  have tested : IR.Cmp.lt.eval first.toUInt64 w.n.toUInt64 = true := by
    rw [cmp_lt (Nat.lt_trans active w.sized) w.sized]
    simp [active]
  refine Fuel.test (c.site 1) rfl rfl tested ?_
  exact Fuel.next (c.site 2) (ok := true) (t := regs w data id_ xs first (reg first) last) rfl more

theorem finish : Returns p pol 2 (scan q w data id_ xs w.n cur last) m true (args w data id_ xs) m := by
  have tested : IR.Cmp.lt.eval w.n.toUInt64 w.n.toUInt64 = false := by
    rw [cmp_lt w.sized w.sized]; simp
  refine Fuel.test (c.site 1) rfl rfl tested ?_
  exact Fuel.finish (c.site 12) rfl

theorem choose (inside : i < xs.size) (fit : i < UInt64.size)
    (result : IR.Cmp.eq.eval (index xs i).toUInt64 first.toUInt64 = eq) : Reach p pol m
    (follow q w data id_ xs first i last)
    ⟨q,if eq then 9 else 5,regs w data id_ xs first (reg i) (reg (index xs i))⟩ 2 := by
  intro out n more
  refine Fuel.next (c.site 3) (ok := true) (t := regs w data id_ xs first (reg i) (reg (index xs i))) ?_ ?_
  · exact loadIndex (id_ := id_) (xs := xs) (i := i) rfl rfl inside fit
  · exact Fuel.test (c.site 4) rfl rfl result more

theorem close (inside : i < xs.size) (fit : i < UInt64.size) (closed : index xs i = first) :
    Reach p pol m (follow q w data id_ xs first i last)
    (scan q w data id_ (normalize xs i) (first+1) (reg i) (reg (index xs i))) 5 := by
  intro out n more
  have eq : IR.Cmp.eq.eval (index xs i).toUInt64 first.toUInt64 = true := by simp [closed,IR.Cmp.eval]
  refine choose c inside fit eq (fuel := n+3) ?_
  let s := regs w data id_ (normalize xs i) first (reg i) (reg (index xs i))
  refine Fuel.next (c.site 9) (ok := true) (t := s) ?_ ?_
  · exact storeIndex (id_ := id_) (xs := xs) (j := i) rfl rfl rfl inside fit
  let t := regs w data id_ (normalize xs i) (first+1) (reg i) (reg (index xs i))
  refine Fuel.next (c.site 10) (ok := true) (t := t) ?_ ?_
  · change Except.ok (⟨true,s.set! 3 (word (first.toUInt64+1)),m⟩ : Reference.Effect) = .ok ⟨true,t,m⟩
    have step : first.toUInt64+1 = (first+1).toUInt64 := by simp
    rw [step]
    rfl
  · exact Fuel.jump (c.site 11) more

end Install

end ViveProofs.Libraries.Resident.KeySort
