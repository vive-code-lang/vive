-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.State

/-! The provider state observed by a synchronous task group.
    Each frame owns a share and borrows one cancellation token.
    Opening a scope changes only their corresponding entries. -/
namespace Vive.Core.Reference.Library.TaskGroup

open Provider.Shared (Cell Bank install)
open SharedCell (full)
open Cancellation (Registry Token put)

abbrev Counts := UInt64 → Nat

def writeCount (s : Counts) (key : UInt64) (n : Nat) : Counts := fun k => if key = k then n else s k

@[ext] structure Store where
  bank : Bank
  shares : Counts
  tokens : Registry

structure Scope where
  base : Store
  id : Lane.Handles
  element : Ty
  shares : Nat
  clones : Nat

def token (clones : Nat) (flag : Bool) : Token := ⟨clones,if flag then 1 else 0⟩

def Scope.state (f : Scope) (c : Cell) (flag : Bool) : Store :=
  ⟨install f.base.bank f.id.queue c,writeCount f.base.shares f.id.queue f.shares,
    put f.base.tokens f.id.token (some (token f.clones flag))⟩

def Scope.ready (f : Scope) (load : σ → Store) (jobs : Value) (flag : Bool) (h : σ) :=
  load h = f.state (.ready f.element (full jobs)) flag

def Scope.busy (f : Scope) (load : σ → Store) (flag : Bool) (h : σ) :=
  load h = f.state (.held f.element) flag

variable {id : UInt64}

@[simp] theorem install_twice : install (install b id x) id y = install b id y := by
  funext k; by_cases eq : id = k <;> simp [install,eq]

@[simp] theorem put_twice : put (put b id x) id y = put b id y := by
  funext k; by_cases eq : k = id <;> simp [put,eq]

@[simp] theorem writes : writeCount (writeCount b id x) id y = writeCount b id y := by
  funext k; by_cases eq : id = k <;> simp [writeCount,eq]

theorem resident {b : Bank} (h : b key = .ready ty (full jobs)) : SharedCell.Resident b key := by
  intro _ _ eq
  rw [h] at eq; cases eq
  exact ⟨jobs,rfl⟩

theorem payload_eq (h : full a = full b) : a = b := by simpa [full] using h

end Vive.Core.Reference.Library.TaskGroup
