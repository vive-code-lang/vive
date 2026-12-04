-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Exchange.Site
import Vive.C.Exchange.Sparse

/-! Project the observable typed residents from the actual Core slots.
For a field exchange the column consists of that field in each occupied
record. Source writes also install the returned value in the item slot. -/
namespace ViveProofs.Renderer.Exchange
open Vive Core Core.Reference Compiler.Optimization.Exchange
open Vive.C.Exchange (Contents Rows)

def column (m : Move) : Option Value → Nat → Option Value
  | some (.buffer _ xs),i => xs[i]?
  | some (.record xs),i => xs.toArray[i]?
  | some (.indexed _ rows),i => match m with
    | .member _ f _ => C.Exchange.member rows f i
    | _ => none
  | _,_ => none

def visible (q : Request) (s : Slots) : Contents Value :=
  C.Exchange.offered (column q.move s[q.store]?.join) ((q.move.other).bind fun i => s[i]?.join)

structure Patch where
  root : Value
  item : Option Value := none

def Patch.visible (m : Move) (p : Patch) := C.Exchange.offered (column m (some p.root)) p.item

def install (q : Request) (s : Slots) (u : Patch) : Slots :=
  let xs := s.set! q.store (some u.root)
  match q.move.other with
  | none => xs
  | some i => xs.set! i u.item

def effect (q : Request) (slots : Slots) (mem : Memory) : Option Patch → Effect
  | none => ⟨false,slots,mem⟩
  | some p => ⟨true,install q slots p,mem⟩

theorem live (read : liveAt slots i = .ok v) : slots[i]?.join = some v := by
  unfold liveAt at read
  cases e : slots[i]?.join <;> rw [e] at read <;> cases read; rfl

def locations (q : Request) (s : Slots) : Prop :=
  q.store < s.size ∧ ∀ i, q.move.other = some i → i < s.size ∧ i ≠ q.store

theorem installed (valid : locations q s) (patch_ : q.move.other = none → p.item = none) :
    visible q (install q s p) = Patch.visible q.move p := by
  unfold visible install Patch.visible
  cases got : q.move.other with
  | none =>
    simp [valid.1,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,patch_ got]
  | some k =>
    obtain ⟨hi,ne⟩ := valid.2 k got
    simp [valid.1,hi,ne,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]

theorem noItem (read : liveAt slots q.store = .ok v) (empty : q.move.other = none) :
    visible q slots = Patch.visible q.move ⟨v,none⟩ := by rw [visible,empty,live read]; rfl

theorem offered (read : liveAt slots q.store = .ok v) (key : q.move.other = some i) (item : liveAt slots i = .ok y) :
    visible q slots = Patch.visible q.move ⟨v,some y⟩ := by
  rw [visible,key,live read]
  change C.Exchange.offered _ slots[i]?.join = _
  rw [live item]; rfl

def root (cap : Option Nat) (xs : Array Value) : Value :=
  match cap with
  | none => .record xs.toList
  | some n => .buffer n xs

def updated (cap : Nat) (xs : Array Value) := Patch.mk (.buffer cap xs) none
def exchanged (cap : Option Nat) (pair : Array Value × Value) := Patch.mk (root cap pair.1) (some pair.2)
def edited (n : Nat) (pair : Rows × Value) := Patch.mk (.indexed n pair.1) (some pair.2)

theorem patch (cap : Option Nat) (m : Move) (xs : Array Value) (y : Value) :
    Patch.visible m ⟨root cap xs,some y⟩ = C.Exchange.dense xs (some y) := by
  cases cap <;> rfl

end ViveProofs.Renderer.Exchange
