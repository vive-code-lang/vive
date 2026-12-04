-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Frame

/-! Interpret the words and descriptors in a symbolic frame. Interpretation commutes with parameter initialization, ordered writes, address passing and the restoration of edited pointer arguments. -/
namespace Vive.C.Callback.Workers

structure Map (W V X Y : Type) where
  word : W → X
  view : V → Y

namespace Map
variable (f : Map W V X Y)

def cell : Cell W V → Cell X Y
  | .vacant => .vacant
  | .loan i => .loan i
  | .word v => .word (f.word v)
  | .bytes v => .bytes (f.view v)

def slots (xs : Slots W V) := xs.map f.cell
def store (s : Store W V) := f.cell ∘ s
def result (r : Return W V) : Return X Y := ⟨r.status,f.slots r.slots⟩
def leaf (l : Leaf W V) : Leaf X Y := ⟨l.symbol,f.slots l.slots,f.result l.returned⟩
def answer (r : Answer W V) : Answer X Y := ⟨f.result r.returned,r.events.map f.leaf⟩

@[simp] theorem size : (f.slots xs).length = xs.length := List.length_map ..
theorem initial : init (f.slots xs) = f.store (init xs) := by
  funext i
  simp only [init,slots,store,Function.comp_apply,List.getElem?_map]
  cases xs[i]? <;> rfl

theorem set : put (f.store s) i (f.cell v) = f.store (put s i v) := by
  funext j
  simp only [put,store,Function.comp_apply]
  split <;> rfl

theorem borrowed : put (f.store s) i (.loan j) = f.store (put s i (.loan j)) := f.set (v := .loan j)

@[simp] theorem home (v : Cell W V) : (f.cell v).home? = v.home? := by cases v <;> rfl
theorem deref : peek (f.store s) i = f.cell (peek s i) := by simp [peek,store]
theorem scope : isolated (f.store s) xs = isolated s xs := by simp [isolated,store]

theorem params : gather (f.store s) k = f.slots (gather s k) := by simp [gather,store,slots,List.map_map]

@[simp] theorem live (c : Cell W V) : (f.cell c).live = c.live := by cases c <;> rfl
@[simp] theorem word_read (c : Cell W V) : (f.cell c).word? = c.word?.map f.word := by cases c <;> rfl
@[simp] theorem bytes_read (c : Cell W V) : (f.cell c).bytes? = c.bytes?.map f.view := by cases c <;> rfl

theorem capture : pass (f.store s) args = (pass s args).map f.slots := by
  induction args with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨p,i⟩ := pair
    simp only [pass,f.deref,f.live,ih]
    split <;> cases pass s rest <;> rfl

theorem restore : retain (f.store s) args (f.slots vs) = (retain s args vs).map f.store := by
  induction args generalizing s vs with
  | nil => cases vs <;> rfl
  | cons a rest ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      obtain ⟨b,i⟩ := a
      change retain (if b then put (f.store s) i (f.cell v) else f.store s) rest (f.slots vs) = _
      cases b <;> simp [retain,f.set,ih]

theorem join : (f.answer one).join (f.answer two) = f.answer (one.join two) := by
  simp [answer,Answer.join,List.map_append]

end Map

end Vive.C.Callback.Workers
