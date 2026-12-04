-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Banking.Store

/-!
# A partially executed private-bank claim

The counter advances at the relaxed atomic fetch-and-add. Until
the holder writes the first identity and clears the pending count,
the logical descriptor reflects the value already acquired. Direct
reservations can occur between any of the holder's instructions.
-/
namespace Vive.C.Service.Runtime.Banking

open Banks (Pair)

inductive Phase where
  | test | empty
  | count (n : Nat)
  | fetched (value : UInt64)
  | stored (value : UInt64)
  | cleared (value : UInt64)
  | cached (value : UInt64)

def Phase.valid (p : Pair) : Phase → Prop
  | .test | .fetched _ => True
  | .empty => p.pending = 0
  | .count n => p.pending = n ∧ n ≠ 0
  | .stored v => p.first = v
  | .cleared v | .cached v => p = ⟨0,v⟩

def Phase.view (w : Store) (key : Nat) : Phase → Store
  | .fetched v | .stored v => w.put key ⟨0,v⟩
  | _ => w

inductive Machine where
  | free (store : Store)
  | held (store : Store) (lane key : Nat) (cur : Phase)

def Machine.valid : Machine → Prop
  | .free _ => True
  | .held s _ k p => p.valid (s.pairs k)

def Machine.view : Machine → Store
  | .free w => w
  | .held w _ key p => p.view w key

def Machine.physical : Machine → Store
  | .free w | .held w .. => w

def Machine.reserve (n : Nat) : Machine → Machine
  | .free s => .free (s.bump n)
  | .held s i key pc => .held (s.bump n) i key pc

theorem Machine.counter (p : Machine) : p.physical.next = p.view.next := by
  cases p with
  | free => rfl
  | held s i key pc => cases pc <;> rfl

theorem Machine.reservation (p : Machine) (n : Nat) : (p.reserve n).view = p.view.bump n := by
  cases p with
  | free => rfl
  | held s i key pc => cases pc <;> rfl

theorem Machine.preserves (ok : Machine.valid p) (n : Nat) : (p.reserve n).valid := by
  cases p <;> exact ok

end Vive.C.Service.Runtime.Banking
