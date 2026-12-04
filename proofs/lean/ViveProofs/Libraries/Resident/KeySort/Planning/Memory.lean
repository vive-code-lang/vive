-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Worker.Memory
import ViveProofs.Libraries.Resident.KeySort.Rows

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Planning

open Stable (Indices Run Runs)
open Stable.Scratch

def identity (m : Memory) : Memory := { m with owners := m.owners + 1 }

theorem zero (site : q.code[pc]? = some (.step (.alloc dst count) y z))
    (read : readArg (packed r s) count = .ok 0)
    (next : At p pol q r y (identity m) (Bank.set s dst (fresh m 0).slot) P) : At p pol q r pc m s P := by
  refine At.advance site (ok := true) ?_ next
  simp [runOp,read,newOwner,Reference.request,identity,fresh,Indices.slot,bind,pure,Except.bind,Except.pure,
    Keys.packed_set,-Array.set!_eq_setIfInBounds]

abbrev acquired (m : Memory) (n : Nat) := grant (grant m n) n
abbrev pair (m : Memory) (n : Nat) := Stable.IndexPlan.Matches (fresh m n) (fresh (grant m n) n)

def enabled (pol : RunPolicy) (m : Memory) (n : Nat) :=
  n = 0 ∨ (permits pol m n ∧ (n = 1 ∨ permits pol (grant m n) n))

/-- Empty output needs an owner identity and zero storage. A singleton
    uses one owner. Larger plans retire one of the two scratch owners. -/
inductive Reservation (pol : RunPolicy) (m : Memory) (n : Nat) : Option Indices → Memory → Prop where
  | zero (len : n = 0) (same : (fresh m n).Same a) : Reservation pol m n (some a) (identity m)
  | single (len : n = 1) (ok : permits pol m n) (same : (fresh m n).Same a) :
      Reservation pol m n (some a) (grant m n)
  | ready (len : 1 < n) (first : permits pol m n) (next : permits pol (grant m n) n)
      (both : pair m n a b) : Reservation pol m n (some a) (retire b (acquired m n))
  | declined (pos : 0 < n) (deny_ : ¬permits pol m n) : Reservation pol m n none (deny m)
  | second (pos : 1 < n) (first : permits pol m n) (decline : ¬permits pol (grant m n) n) :
      Reservation pol m n none (Path.secondRefusal.after m)

theorem Reservation.accepted (h : Reservation pol m n out after) : out.isSome = true ↔ enabled pol m n := by
  cases h with
  | zero len _ => exact ⟨fun _ => .inl len,fun _ => rfl⟩
  | single len ok _ => exact ⟨fun _ => .inr ⟨ok,.inl len⟩,fun _ => rfl⟩
  | ready _ x y _ => exact ⟨fun _ => .inr ⟨x,.inr y⟩,fun _ => rfl⟩
  | declined pos no =>
    simp [enabled,show n ≠ 0 by omega,no]
  | second pos _ no =>
    simp [enabled,show n ≠ 0 by omega,show n ≠ 1 by omega,no]

theorem Reservation.size (h : Reservation pol m n (some a) after) : a.size = n := by
  cases h with
  | zero _ same | single _ _ same => simpa using same.size
  | ready _ _ _ both =>
    rcases both with ⟨x,_⟩ | ⟨_,x⟩ <;> simpa using x.size

theorem Reservation.capacity (h : Reservation pol m n out after) :
    after.held = m.held + if out.isSome then n else 0 := by
  cases h with
  | zero len _ => simp [len,identity]
  | single => rfl
  | ready _ _ _ both =>
    rcases both with ⟨_,x⟩ | ⟨x,_⟩ <;> simp [retire,acquired,grant,x.size]
  | declined | second => rfl

end Planning

end ViveProofs.Libraries.Resident.KeySort
