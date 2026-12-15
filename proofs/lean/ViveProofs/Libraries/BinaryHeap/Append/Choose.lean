-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Append.Paths

namespace ViveProofs.Libraries.BinaryHeap.Append

open Vive.Core Reference Library IndexedSort
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

private def score (n cap : Nat) := if n≤cap then 1 else 0
private theorem width (n cap : Nat) : score n cap<UInt64.size := by unfold score; split <;> decide

private theorem priority (x y : HeapAt k) :
    let a := score (total x y) x.cap
    let b := score (total x y) y.cap
    prefer x y ↔ b<a ∨ a=b ∧ y.xs.size≤x.xs.size := by
  by_cases a : total x y≤x.cap <;> by_cases b : total x y≤y.cap <;> simp [score,prefer,a,b]

private theorem select (site : q.code[pc]?=some (.step (.select .le dst a b (.lit 1) (.lit 0)) y z))
    (fit : n<UInt64.size) (wide : cap<UInt64.size)
    (len : readArg (packed 15 s) a=.ok n.toUInt64) (size : readArg (packed 15 s) b=.ok cap.toUInt64)
    (next : At p pol q 15 y m (s.put dst (score n cap).toUInt64) P) : At p pol q 15 pc m s P := by
  refine At.write site dst _ ?_ next
  simp only [runOp,len,size,cmp_le fit wide,bind,pure,Except.bind,Except.pure,packed_set]
  by_cases room : n≤cap <;> simp [room,score,readArg,pure,Except.pure,Bank.put,packed_set,-Array.set!_eq_setIfInBounds]

theorem choose (g : Layout p q k) (x y : HeapAt k) (fit : total x y<UInt64.size) :
    Runs p pol q m (if prefer x y then joined x y (pair x y) pol m else joined y x (pair x y) pol m)
      13 (inputs x y) := by
  let n := total x y
  let a := score n x.cap
  let b := score n y.cap
  have left := width n x.cap
  have right := width n y.cap
  have pick : prefer x y ↔ b<a ∨ a=b ∧ y.xs.size≤x.xs.size := priority x y
  intro s
  refine At.write (g.body.site 13) 10 x.cap.toUInt64 rfl ?_
  refine select (g.body.site 14) fit x.capacity rfl rfl ?_
  refine At.set (g.body.site 15) a.toUInt64 rfl ?_
  refine At.write (g.body.site 16) 13 y.cap.toUInt64 rfl ?_
  refine select (g.body.site 17) fit y.capacity rfl rfl ?_
  refine At.set (g.body.site 18) b.toUInt64 rfl ?_
  refine At.lt (g.body.site 19) right left rfl rfl ?_ ?_
  · intro better
    rw [if_pos (pick.mpr (.inl better))]
    exact At.rebase (forward g x y fit) rfl
  intro smaller
  refine Resident.testEq (g.body.site 20) rfl rfl left right ?_ ?_
  · intro equal
    refine Resident.testLE (g.body.site 21) y.ordered.width x.ordered.width rfl rfl ?_ ?_
    · intro larger
      rw [if_pos (pick.mpr (.inr ⟨equal,larger⟩))]
      exact At.rebase (forward g x y fit) rfl
    intro less
    rw [if_neg (fun h => (pick.mp h).elim smaller (fun e => Nat.not_le_of_lt less e.2))]
    exact At.rebase (backward g x y fit) rfl
  intro different
  rw [if_neg (fun h => (pick.mp h).elim smaller (fun e => different e.1))]
  exact At.rebase (backward g x y fit) rfl

end ViveProofs.Libraries.BinaryHeap.Append
