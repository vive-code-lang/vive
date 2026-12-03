-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Calls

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

def args (v : View α) (x y z : Nat) (choice : Option Nat) : Slots :=
  #[v.slot,reg (v.pos x),reg (v.pos y),reg (v.pos z),choice.bind fun i => reg (v.pos i)]

def result (v : View α) (x y z : Nat) (m : Memory) : Post := fun ok out t =>
  ∃ choice, ok = choice.isSome ∧ out = args v x y z choice ∧ t = m ∧
    match choice with
    | none => v.mayRefuse
    | some k => Median v.order (v.read m) x y z k

private def entry (v : View α) (x y z : Nat) (s : Bank) :=
  ((((s.set 0 v.slot).set 1 (reg (v.pos x))).set 2 (reg (v.pos y))).set 3 (reg (v.pos z))).set 4 none

private def choose (v : View α) (x y z i j : Nat) (r : UInt64) (s : Bank) :=
  ((((entry v x y z s).put 5 r).set 6 (reg (v.pos i))).set 7 (reg (v.pos j))).set 10 (reg (v.pos z))

private abbrev PC (g : Kernel p q) (pol : RunPolicy) := At p pol g.h.pivot.proc 11

variable {v : View α} (g : Kernel p q) (a : Access p pol g.h v) (ready : v.ready m) (high : z < v.n)

include a ready high in
private theorem check (left : i < v.n) (right : j < v.n) (pair : Pair x y i j)
    (le : v.order.le (v.read m i) (v.read m j)) (r : UInt64) (s : Bank) :
    PC g pol 10 m (choose v x y z i j r s) (result v x y z m) := by
  refine At.drop (g.pivot.site 10) r rfl rfl ?_
  refine a.compare (g.pivot.site 11) ready right high rfl (fun _ => rfl) ?_ ?_
  rotate_left
  · intro denied
    exact At.finish (g.pivot.site 19) (args v x y z none) rfl ⟨none,rfl,rfl,rfl,denied⟩
  intro rank cmp
  refine At.eq (g.pivot.site 12) rank rfl ?_ ?_
  · intro upper
    have higher := cmp.upper upper
    refine At.drop (g.pivot.site 15) rank rfl rfl ?_
    refine a.compare (g.pivot.site 16) ready left high rfl (fun _ => rfl) ?_ ?_
    · intro cmp_ rel
      refine At.selectEq (g.pivot.site 17) cmp_ (v.pos i).toUInt64 (v.pos z).toUInt64 rfl rfl rfl (fun _ => rfl) ?_ ?_
      · intro gt
        exact At.finish (g.pivot.site 18) (args v x y z (some i)) rfl
          ⟨some i,rfl,rfl,rfl,.low pair ⟨rel.upper gt,le⟩⟩
      · intro low
        exact At.finish (g.pivot.site 18) (args v x y z (some z)) rfl
          ⟨some z,rfl,rfl,rfl,.last pair ⟨rel.left low,higher⟩⟩
    · intro denied
      exact At.finish (g.pivot.site 19) (args v x y z none) rfl ⟨none,rfl,rfl,rfl,denied⟩
  · intro low
    refine At.write (g.pivot.site 13) 4 (v.pos j).toUInt64 rfl ?_
    exact At.finish (g.pivot.site 14) (args v x y z (some j)) rfl
      ⟨some j,rfl,rfl,rfl,.high pair ⟨le,cmp.left low⟩⟩

include a ready high in
theorem run (left : x < v.n) (right : y < v.n) :
    Produces p pol (Machine.frame g.h.pivot.proc (args v x y z none)) m (result v x y z m) := by
  refine Produces.start g.pivot (s := entry v x y z Bank.empty) (n := 11) ?_ rfl
  refine At.write (g.pivot.site 0) 8 (v.pos x).toUInt64 rfl ?_
  refine At.write (g.pivot.site 1) 9 (v.pos y).toUInt64 rfl ?_
  refine At.write (g.pivot.site 2) 10 (v.pos z).toUInt64 rfl ?_
  refine a.compare (g.pivot.site 3) ready left right rfl (fun _ => rfl) ?_ ?_
  · intro rank cmp
    refine At.eq (g.pivot.site 4) rank rfl ?_ ?_
    · intro gt
      refine At.write (g.pivot.site 8) 6 (v.pos y).toUInt64 rfl ?_
      refine At.write (g.pivot.site 9) 7 (v.pos x).toUInt64 rfl ?_
      exact At.rebase (check g a ready high right left (.inr ⟨rfl,rfl⟩) (cmp.upper gt) rank) rfl
    · intro low
      refine At.write (g.pivot.site 5) 6 (v.pos x).toUInt64 rfl ?_
      refine At.write (g.pivot.site 6) 7 (v.pos y).toUInt64 rfl (At.jump (g.pivot.site 7) ?_)
      exact At.rebase (check g a ready high left right (.inl ⟨rfl,rfl⟩) (cmp.left low) rank) rfl
  · intro denied
    exact At.finish (g.pivot.site 19) (args v x y z none) rfl ⟨none,rfl,rfl,rfl,denied⟩

end Pivot

end ViveProofs.Libraries.IndexedSort
