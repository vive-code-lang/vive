-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Mutable

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Pivot

def Pair (x y lo hi : Nat) := (lo = x ∧ hi = y) ∨ (lo = y ∧ hi = x)

def Between (o : Order α) (x y z : α) := o.le x y ∧ o.le y z

/-- The chosen index is the middle of the three original positions
    in some nondecreasing arrangement of their keys. -/
inductive Median {α : Type} (o : Order α) (xs : Sequence α) (x y z : Nat) : Nat → Prop
  | high (pair : Pair x y i j) (value : Between o (xs i) (xs j) (xs z)) : Median o xs x y z j
  | low (pair : Pair x y i j) (value : Between o (xs z) (xs i) (xs j)) : Median o xs x y z i
  | last (pair : Pair x y i j) (value : Between o (xs i) (xs z) (xs j)) : Median o xs x y z z

theorem Median.member (m : Median o xs x y z chosen) : chosen = x ∨ chosen = y ∨ chosen = z := by
  cases m <;> unfold Pair at * <;> omega

end Pivot

namespace Mutable
namespace Pivot

open IndexedSort.Pivot (Pair Median)

def firstSlot : Receiver → Nat
  | .view => 8
  | .slice .. => 4

def start : Receiver → Nat
  | .view => 3
  | .slice .. => 0

structure Layout (p : Checked) (row : Receiver) where
  pivot : Target p
  cmp : Target p
  site (i : Nat) : pivot.proc.code[start row+i]? = (pivotTail row.inputs (firstSlot row) (start row) cmp.name)[i]?

variable {α σ : Type} {row : Receiver}

def args (row : Receiver) (v : Range α σ) (xs : σ) (x y z : Nat) (choice : Option Nat) : Slots :=
  row.args (v.root xs) ++ #[reg (v.pos x),reg (v.pos y),reg (v.pos z),choice.bind fun i => reg (v.pos i)]

def result (row : Receiver) (v : Range α σ) (xs : σ) (x y z : Nat) : Post := fun ok out m =>
  ∃ choice, ok = choice.isSome ∧ out = args row v xs x y z choice ∧ m = v.mem xs ∧
    match choice with
    | none => v.mayRefuse
    | some k => Median v.order (v.read xs) x y z k

def entry (row : Receiver) (v : Range α σ) (xs : σ) (x y z : Nat) (s : Bank) :=
  let setPositions (s : Bank) (startSlot : Nat) :=
    ((s.set startSlot (reg (v.pos x))).set (startSlot+1) (reg (v.pos y))).set (startSlot+2) (reg (v.pos z))
  let s := setPositions (row.bank (v.root xs) s) row.size
  let s := setPositions s (firstSlot row)
  (s.set (row.size+3) none).set (row.size+4) none

private def choose (row : Receiver) (v : Range α σ) (xs : σ) (x y z i j : Nat) (r : UInt64) (s : Bank) :=
  let s := (entry row v xs x y z s).put (row.size+4) r
  (s.set (row.size+5) (reg (v.pos i))).set (row.size+6) (reg (v.pos j))

private abbrev PC (g : Layout p row) (pol : RunPolicy) (pc : Nat) :=
  At p pol g.pivot.proc 11 (start row+pc)

variable {v : Range α σ} {m : σ} (g : Layout p row) (a : Access v row g.cmp swapAt pol)
  (ready : v.ready m) (high : z < v.n)

include a ready high in
private theorem check (left : i < v.n) (right : j < v.n) (pair : Pair x y i j)
    (le : v.order.le (v.read m i) (v.read m j)) (r : UInt64) (s : Bank) :
    PC g pol 7 (v.mem m) (choose row v m x y z i j r s) (result row v m x y z) := by
  refine At.drop (g.site 7) r slots_rfl ?_
  refine a.compare (g.site 8) ready right high slots_rfl (fun _ => slots_rfl) ?_ ?_
  rotate_left
  · intro denied
    exact At.finish (g.site 16) (args row v m x y z none) slots_rfl ⟨none,rfl,rfl,rfl,denied⟩
  intro rank cmp
  refine At.eq (g.site 9) rank slots_rfl ?_ ?_
  · intro upper
    have higher := cmp.upper upper
    refine At.drop (g.site 12) rank slots_rfl ?_
    refine a.compare (g.site 13) ready left high slots_rfl (fun _ => slots_rfl) ?_ ?_
    · intro cmp_ rel
      refine At.selectEq (g.site 14) cmp_ (v.pos i).toUInt64 (v.pos z).toUInt64 slots_rfl slots_rfl slots_rfl ?_ ?_
      · intro gt
        exact At.finish (g.site 15) (args row v m x y z (some i)) slots_rfl
          ⟨some i,rfl,rfl,rfl,.low pair ⟨rel.upper gt,le⟩⟩
      · intro low
        exact At.finish (g.site 15) (args row v m x y z (some z)) slots_rfl
          ⟨some z,rfl,rfl,rfl,.last pair ⟨rel.left low,higher⟩⟩
    · intro denied
      exact At.finish (g.site 16) (args row v m x y z none) slots_rfl ⟨none,rfl,rfl,rfl,denied⟩
  · intro low
    refine At.set (g.site 10) (v.pos j).toUInt64 slots_rfl ?_
    exact At.finish (g.site 11) (args row v m x y z (some j)) slots_rfl
      ⟨some j,rfl,rfl,rfl,.high pair ⟨le,cmp.left low⟩⟩

include a ready high in
theorem run (left : x < v.n) (right : y < v.n) (s : Bank) :
    PC g pol 0 (v.mem m) (entry row v m x y z s) (result row v m x y z) := by
  refine a.compare (g.site 0) ready left right slots_rfl (fun _ => slots_rfl) ?_ ?_
  · intro rank cmp
    refine At.eq (g.site 1) rank slots_rfl ?_ ?_
    · intro gt
      refine At.set (g.site 5) (v.pos y).toUInt64 slots_rfl ?_
      refine At.set (g.site 6) (v.pos x).toUInt64 slots_rfl ?_
      exact check g a ready high right left (.inr ⟨rfl,rfl⟩) (cmp.upper gt) rank s
    · intro low
      refine At.set (g.site 2) (v.pos x).toUInt64 slots_rfl ?_
      refine At.set (g.site 3) (v.pos y).toUInt64 slots_rfl (At.jump (g.site 4) ?_)
      exact check g a ready high left right (.inl ⟨rfl,rfl⟩) (cmp.left low) rank s
  · intro denied
    exact At.finish (g.site 16) (args row v m x y z none) slots_rfl ⟨none,rfl,rfl,rfl,denied⟩

end Pivot
end Mutable

namespace Pivot

def args (v : View α) (x y z : Nat) (choice : Option Nat) : Slots :=
  #[v.slot,reg (v.pos x),reg (v.pos y),reg (v.pos z),choice.bind fun i => reg (v.pos i)]

def result (v : View α) (x y z : Nat) (m : Memory) : Post :=
  Mutable.Pivot.result .view v.mutable m x y z

private def entry (v : View α) (x y z : Nat) (s : Bank) :=
  ((((s.set 0 v.slot).set 1 (reg (v.pos x))).set 2 (reg (v.pos y))).set 3 (reg (v.pos z))).set 4 none

private def layout (g : Kernel p q) : Mutable.Pivot.Layout p .view where
  pivot := g.h.pivot
  cmp := g.h.cmp
  site i := by
    rw [g.pivot.site]
    change (pivotCode g.h)[3+i]? = _
    rw [Nat.add_comm 3 i]
    rfl

variable {v : View α} (g : Kernel p q) (a : Access p pol g.h v) (ready : v.ready m) (high : z < v.n)

include a ready high in
theorem run (left : x < v.n) (right : y < v.n) :
    Produces p pol (Machine.frame g.h.pivot.proc (args v x y z none)) m (result v x y z m) := by
  refine Produces.start g.pivot (s := entry v x y z Bank.empty) (n := 11) ?_ rfl
  refine At.set (g.pivot.site 0) (v.pos x).toUInt64 rfl ?_
  refine At.set (g.pivot.site 1) (v.pos y).toUInt64 rfl ?_
  refine At.set (g.pivot.site 2) (v.pos z).toUInt64 rfl ?_
  exact At.rebase (Mutable.Pivot.run (layout g) a.mutable ready high left right) rfl

end Pivot
end ViveProofs.Libraries.IndexedSort
