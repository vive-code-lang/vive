-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Kernel
import ViveProofs.Libraries.IndexedSort.Workers.Pivot

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Pivot

open IndexedSort.Pivot

def args (v : Window) (data : Storage) (x y z : Nat) (choice : Option Nat) : Slots :=
  v.childArgs data ++ #[reg x,reg y,reg z,choice.bind reg]

def result (v : Window) (data : Storage) (x y z : Nat) (m : Memory) : Post := fun ok out t =>
  ∃ choice, ok = choice.isSome ∧ out = args v data x y z choice ∧ t = m ∧
    match choice with
    | none => v.mayRefuse
    | some k => Median v.order (v.read data) x y z k

private def entry (v : Window) (data : Storage) (x y z : Nat) (s : Bank) :=
  ((((v.child data s).set 4 (reg x)).set 5 (reg y)).set 6 (reg z)).set 7 none

private def choose (v : Window) (data : Storage) (x y z i j : Nat) (r : UInt64) (s : Bank) :=
  ((((entry v data x y z s).put 8 r).set 9 (reg i)).set 10 (reg j)).set 13 (reg z)

private abbrev PC (g : Engine p) (pol : RunPolicy) := At p pol g.pivot.proc 14

variable {v : Window} (g : Engine p) (a : g.Accepts v) (ready : v.Valid data) (high : z < v.n)

include a ready high in
private theorem check (left : i < v.n) (right : j < v.n) (pair : Pair x y i j)
    (le : v.order.le (v.read data i) (v.read data j)) (r : UInt64) (s : Bank) :
    PC g pol 10 m (choose v data x y z i j r s) (result v data x y z m) := by
  refine At.drop (g.pivot_.site 10) r rfl rfl ?_
  refine a.compare (g.pivot_.site 11) ready right high rfl (fun _ => rfl) ?_ ?_
  rotate_left
  · intro denied
    exact At.finish (g.pivot_.site 19) (args v data x y z none) rfl ⟨none,rfl,rfl,rfl,denied⟩
  intro rank cmp
  refine At.eq (g.pivot_.site 12) rank rfl ?_ ?_
  · intro upper
    have higher := cmp.upper upper
    refine At.drop (g.pivot_.site 15) rank rfl rfl ?_
    refine a.compare (g.pivot_.site 16) ready left high rfl (fun _ => rfl) ?_ ?_
    · intro cmp_ rel
      refine At.selectEq (g.pivot_.site 17) cmp_ i.toUInt64 z.toUInt64 rfl rfl rfl (fun _ => rfl) ?_ ?_
      · intro gt
        exact At.finish (g.pivot_.site 18) (args v data x y z (some i)) rfl
          ⟨some i,rfl,rfl,rfl,.low pair ⟨rel.upper gt,le⟩⟩
      · intro low
        exact At.finish (g.pivot_.site 18) (args v data x y z (some z)) rfl
          ⟨some z,rfl,rfl,rfl,.last pair ⟨rel.left low,higher⟩⟩
    · intro denied
      exact At.finish (g.pivot_.site 19) (args v data x y z none) rfl ⟨none,rfl,rfl,rfl,denied⟩
  · intro low
    refine At.write (g.pivot_.site 13) 7 j.toUInt64 rfl ?_
    exact At.finish (g.pivot_.site 14) (args v data x y z (some j)) rfl
      ⟨some j,rfl,rfl,rfl,.high pair ⟨le,cmp.left low⟩⟩

include a ready high in
theorem run (left : x < v.n) (right : y < v.n) :
    Produces p pol (Machine.frame g.pivot.proc (args v data x y z none)) m (result v data x y z m) := by
  refine Produces.start g.pivot_ (s := entry v data x y z Bank.empty) (n := 14) ?_ rfl
  refine At.write (g.pivot_.site 0) 11 x.toUInt64 rfl ?_
  refine At.write (g.pivot_.site 1) 12 y.toUInt64 rfl ?_
  refine At.write (g.pivot_.site 2) 13 z.toUInt64 rfl ?_
  refine a.compare (g.pivot_.site 3) ready left right rfl (fun _ => rfl) ?_ ?_
  · intro rank cmp
    refine At.eq (g.pivot_.site 4) rank rfl ?_ ?_
    · intro gt
      refine At.write (g.pivot_.site 8) 9 y.toUInt64 rfl ?_
      refine At.write (g.pivot_.site 9) 10 x.toUInt64 rfl ?_
      exact At.rebase (check g a ready high right left (.inr ⟨rfl,rfl⟩) (cmp.upper gt) rank) rfl
    · intro low
      refine At.write (g.pivot_.site 5) 9 x.toUInt64 rfl ?_
      refine At.write (g.pivot_.site 6) 10 y.toUInt64 rfl (At.jump (g.pivot_.site 7) ?_)
      exact At.rebase (check g a ready high left right (.inl ⟨rfl,rfl⟩) (cmp.left low) rank) rfl
  · intro denied
    exact At.finish (g.pivot_.site 19) (args v data x y z none) rfl ⟨none,rfl,rfl,rfl,denied⟩

end Pivot

end ViveProofs.Libraries.Resident
