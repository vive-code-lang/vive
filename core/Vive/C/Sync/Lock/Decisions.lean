-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Mutex
import Vive.C.Sync.Lock.Flow

/-! State the external decisions for a path. The preconditions mention allocator results, mutex errors and ownership identity, and the count observation made by close. Internal descriptor updates, storage reads and writes, and the value returned by an edit are derived by the interpreter. -/
namespace Vive.C.Sync.Lock

variable {h : Heap} {x : Keys}

def compatible (base : Heap) (actor : Nat) (op : Event UInt64) (e : Choices) :=
  match op.request,op.reply with
  | .init,.refused => e.data = none
  | .init,.buffer b => e.data = some b.data
  | .create _,.refused => legal base.shared e.source.key ∧ (e.source.key = none ∨ e.source.initialized = false)
  | .create _,.id k => e.source.key = some k ∧ e.source.initialized = true
  | .lock ..,.refused => e.source.denied = true
  | .lock ..,.buffer _ => e.source.denied = false ∧ e.source.actor = actor
  | .unlock ..,_ => e.source.actor = actor
  | .close _,.refused => e.source.observed.getD 0 ≠ 0
  | .close _,.buffer _ => e.source.observed.getD 0 = 0
  | _,_ => True

def offers (base : Heap) (actor : Nat) (service : Service) : Nat → List (Event UInt64) → Prop
  | _,[] => True
  | i,ev::xs => compatible base actor ev (service i ev.request) ∧ offers base actor service (i+1) xs

def Room (h : Heap) (x : Keys) := h.cells x.data = none ∧ x.data ≠ 0
def Open (h : Heap) (x : Keys) := h.shared x.lock = none ∧ x.lock ≠ 0
def Ready (h : Heap) (x : Keys) : PathKind → Prop
  | .exhausted => True
  | .refused => Room h x
  | .worked .. => Room h x ∧ Open h x

def Fires (header text : String) (base : Heap) (actor : Nat) (h : Heap) (event : Event UInt64) (after_ : Heap) :=
  ∀ e, compatible base actor event e → Served header text e h event after_

inductive Chain (header text : String) (base : Heap) (actor : Nat) : Heap → List (Event UInt64) → Heap → Prop
  | nil : Chain header text base actor before [] before
  | cons (one : Fires header text base actor a op b) (more : Chain header text base actor b xs c) :
      Chain header text base actor a (op::xs) c

theorem Fires.once (f : Fires header text base actor h op u) : Chain header text base actor h [op] u := .cons f .nil

theorem Fires.repeat_ (f : Fires header text base actor h op h) (n : Nat) :
    Chain header text base actor h (List.replicate n op) h := by
  induction n with
  | zero => exact .nil
  | succ _ ih => exact .cons f ih

theorem Chain.append (front : Chain header text base actor h xs mid) (back : Chain header text base actor mid ys k) :
    Chain header text base actor h (xs++ys) k := by
  induction front with
  | nil => exact back
  | cons one _ ih => exact .cons one (ih back)

theorem Chain.served (chain : Chain header text base actor h xs end_) (supply : offers base actor service i xs) :
    ∃ es, Issued header text service i h xs end_ es := by
  induction chain generalizing i with
  | nil => exact ⟨[],.nil⟩
  | cons one _ ih =>
    obtain ⟨_,given⟩ := one _ supply.1
    obtain ⟨_,more⟩ := ih supply.2
    exact ⟨_,.more given more⟩

end Vive.C.Sync.Lock
