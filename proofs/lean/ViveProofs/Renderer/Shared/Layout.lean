-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.Arguments

/-! A nested stack frame uses fresh addresses for its own objects.
    Borrowed objects keep their addresses throughout the invocation.
    The address map stays injective even when several value arguments
    name the same object or also name a pointer argument. -/
namespace ViveProofs.Renderer.Shared
open Vive.C.Scalar Vive.C.Scalar.Shared
variable {f : Frame} {site : Invocation} {addr : Address} {n i j k : Nat} {heap : Store}

structure Valid (f : Frame) (heap : Store) : Prop where
  distinct : Distinct f
  bounded : Bounded f.limit heap

structure Loan (f : Frame) (site : Invocation) (addr : Address) : Prop where
  distinct : Distinct f
  separate : site.separate addr
  live : ∀ {i k}, borrowed site addr i = some k → f.slot k < f.limit

theorem loan (good : Valid f heap) (ok : site.accepts params (f.resolve addr) heap) : Loan f site addr := by
  have accepted := (accepts_iff good.distinct).mp ok
  refine ⟨good.distinct,accepted.1,?_⟩
  intro i k ptr
  obtain ⟨_,_,_,cell⟩ := points_to accepted ptr
  exact earlier good.bounded cell

theorem borrowed_slot (arg : borrowed site addr i = some k) : (f.nest site addr n).slot i = f.slot k := by
  simp [Frame.nest,physical,arg]

theorem fresh_slot (arg : borrowed site addr i = none) : (f.nest site addr n).slot i = f.limit + i := by
  simp [Frame.nest,physical,arg]

theorem shared_cell (arg : borrowed site addr i = some k) (store : Store) :
    (f.nest site addr n).view store i = f.view store k :=
  congrArg store (borrowed_slot arg)

theorem Loan.nested (l : Loan f site addr) : Distinct (f.nest site addr n) := by
  intro i j eq
  cases a : borrowed site addr i <;> cases b : borrowed site addr j
  · rw [fresh_slot a,fresh_slot b] at eq
    omega
  · rw [fresh_slot a,borrowed_slot b] at eq
    have old := l.live b
    omega
  · rw [borrowed_slot a,fresh_slot b] at eq
    have old := l.live a
    omega
  · rw [borrowed_slot a,borrowed_slot b] at eq
    rw [l.distinct eq] at a
    have same := (referent_iff l.separate).mpr a
    have same' := (referent_iff l.separate).mpr b
    exact Option.some.inj (same.symm.trans same')

abbrev Outside (f : Frame) (i : Nat) := ∀ j, f.slot j ≠ i

theorem outside_child (inside : i < f.limit) (absent : ∀ j k, borrowed site addr j = some k → f.slot k ≠ i) :
    Outside (f.nest site addr n) i := by
  intro j
  cases ptr : borrowed site addr j with
  | none => rw [fresh_slot ptr]; omega
  | some k => rw [borrowed_slot ptr]; exact absent j k ptr

theorem Loan.unlent (l : Loan f site addr) (inside : f.slot i < f.limit) (empty : site.referent addr i = none) :
    Outside (f.nest site addr n) (f.slot i) := by
  apply outside_child inside
  intro j k ptr eq
  have same := (referent_iff l.separate).mpr ptr
  rw [l.distinct eq,empty] at same
  cases same

end ViveProofs.Renderer.Shared
