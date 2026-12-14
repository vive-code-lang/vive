-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

variable {p : Checked} {q : CheckedProc} {op : Option String} (c : Body q (code op) 3)
  {w : Window} {id_ : Nat} {xs : Table} {pol : RunPolicy} {m : Memory} {data : Storage}
  {cur last : Option Value} {first i : Nat}

include c

theorem enter : Reach p pol m (Machine.frame q (args w data id_ xs op.isSome))
    (scan q w data id_ xs 0 none none op.isSome) 1 := by
  intro out n more
  simp only [Machine.frame,entry_vacant_locals c.vacant]
  cases op <;> exact Fuel.next (c.site 0) (ok := true) (by rfl) more

theorem begin_ (active : first < w.n) : Reach p pol m
    (scan q w data id_ xs first cur last op.isSome) (follow q w data id_ xs first first last op.isSome) 2 := by
  intro out n more
  simp only [follow,↓reduceIte] at more
  have tested : IR.Cmp.lt.eval first.toUInt64 w.n.toUInt64 = true := by
    rw [cmp_lt (Nat.lt_trans active w.sized) w.sized]; simp [active]
  cases op <;> (
    refine Fuel.test (c.site 1) rfl rfl tested ?_
    exact Fuel.next (c.site 2) (ok := true) (by rfl) more)

theorem finish : Returns p pol 2 (scan q w data id_ xs w.n cur last op.isSome) m true
    (args w data id_ xs op.isSome) m := by
  have tested : IR.Cmp.lt.eval w.n.toUInt64 w.n.toUInt64 = false := by
    rw [cmp_lt w.sized w.sized]; simp
  cases op <;> (
    refine Fuel.test (c.site 1) rfl rfl tested ?_
    exact Fuel.finish (c.site 13) rfl)

theorem choose (inside : i < xs.size) (fit : i < UInt64.size)
    (result : IR.Cmp.eq.eval (index xs i).toUInt64 first.toUInt64 = eq) : Reach p pol m
    (follow q w data id_ xs first i last op.isSome)
    ⟨q,if eq then (if i = first then 11 else 10) else 5,regs w data id_ xs first (reg i) (reg (index xs i)) op.isSome⟩ 2 := by
  intro out n more
  let t := regs w data id_ xs first (reg i) (reg (index xs i)) op.isSome
  by_cases pivot : i = first
  case' pos => subst first; simp only [follow,↓reduceIte] at more ⊢
  case' neg => simp only [follow,if_neg pivot] at more ⊢
  all_goals cases op <;> (
    refine Fuel.next (c.site _) (ok := true) (t := t) ?_ ?_
    · exact loadIndex (id_ := id_) (xs := xs) (i := i) rfl rfl inside fit
    · exact Fuel.test (c.site _) rfl rfl result more)

theorem close (inside : i < xs.size) (fit : i < UInt64.size) (closed : index xs i = first) :
    Reach p pol m (follow q w data id_ xs first i last op.isSome)
      (scan q w data id_ (normalize xs i) (first+1) (reg i) (reg (index xs i)) op.isSome)
      (if i = first then 4 else 5) := by
  intro out n more
  have eq : IR.Cmp.eq.eval (index xs i).toUInt64 first.toUInt64 = true := by simp [closed,IR.Cmp.eval]
  let s := regs w data id_ (normalize xs i) first (reg i) (reg (index xs i)) op.isSome
  let t := regs w data id_ (normalize xs i) (first+1) (reg i) (reg (index xs i)) op.isSome
  let cursor := if op.isSome then 5 else 3
  have advance : Returns p pol (n+2) ⟨q,11,s⟩ m true out m := by
    cases op <;> (
      refine Fuel.next (c.site 11) (ok := true) (t := t) ?_ ?_
      · change Except.ok (⟨true,s.set! cursor (word (first.toUInt64+1)),m⟩ : Reference.Effect) = .ok ⟨true,t,m⟩
        rw [show first.toUInt64+1 = (first+1).toUInt64 by simp]
        rfl
      · exact Fuel.jump (c.site 12) more)
  by_cases pivot : i = first
  · rw [if_pos pivot]
    refine choose c inside fit eq (fuel := n+2) ?_
    have element : xs[i] = i.toUInt64 := by
      rw [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit]
      simpa [index,inside] using closed.trans pivot.symm
    have fixed : normalize xs i = xs := by simp [normalize,put,←element,Array.setIfInBounds,inside]
    simpa only [if_pos pivot,↓reduceIte,s,fixed] using advance
  · rw [if_neg pivot]
    refine choose c inside fit eq (fuel := n+3) ?_
    simp only [if_neg pivot,↓reduceIte]
    cases op <;> exact Fuel.next (c.site 10) (ok := true) (t := s)
      (storeIndex (id_ := id_) (xs := xs) (j := i) rfl rfl rfl inside fit) advance

end Apply

end ViveProofs.Libraries.Resident.Stable
