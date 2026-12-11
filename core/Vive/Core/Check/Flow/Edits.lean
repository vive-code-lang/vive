-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Touches
import Vive.Core.Check.Flow.Pairs

/-! A successful source transfer preserves the frame width and the state
    of every slot outside its potential writes. Only opening an in-place
    nominal product introduces a partitioned owner. -/
namespace Vive.Core.Check.Flow

open Result

def Partitionable (c : TransferScope) (i : Nat) :=
  (∃ name args, (c.slot i).ty = .named name args) ∧ ∃ fields, partition c.slot i fields

def ordinary (v : SlotState) := !(v matches .partitioned ..)

theorem borrowed_ordinary (hit : borrowState d s dst src field more = .ok v) : ordinary v := by
  unfold borrowState at hit
  repeat' first | obtain ⟨_,_,hit⟩ := bind_ok hit | split at hit | simp only at hit | contradiction
  all_goals cases Except.ok.inj hit; rfl

structure Edited (c : TransferScope) (op : Op) (first last : Live) : Prop where
  cell : ∀ i, last[i]! = first[i]! ∨ (touches op i ∧ (ordinary last[i]! ∨ Partitionable c i))
  width : last.size = first.size

theorem Edited.outside (edit : Edited c op a b) : Outside op a b :=
  fun i untouched => ((edit.cell i).resolve_right fun changed => untouched changed.1).symm

theorem Edited.refl : Edited c op s s := ⟨fun _ => .inl rfl,rfl⟩

theorem set_cell [Inhabited α] (t : Array α) (i j : Nat) (v : α) :
    (t.set! i v)[j]! = if i = j ∧ i < t.size then v else t[j]! := by
  by_cases ix : i < t.size
  · by_cases eq : i = j
    · subst j
      simp [Array.set!,Array.setIfInBounds,ix,getElem!_def]
    simp [Array.set!,Array.setIfInBounds,ix,getElem!_def,eq]
  simp [Array.set!,Array.setIfInBounds,ix]

theorem Edited.update (prev : Edited c op s t) (touch : touches op i)
    (valid : ordinary v ∨ Partitionable c i) : Edited c op s (t.set! i v) := by
  refine ⟨?_,by simpa [Array.set!] using prev.width⟩
  intro k
  rw [set_cell]
  split
  · rename_i hit
    cases hit.1
    exact .inr ⟨touch,valid⟩
  exact prev.cell k

theorem Edited.put (prev : Edited c op s t) (touch : touches op i) (ok : ordinary v) :
    Edited c op s (t.set! i v) := prev.update touch (.inl ok)

theorem Edited.mark (prev : Edited c op s t) (touch : touches op i) (live : Bool) :
    Edited c op s (Check.mark t i live) := prev.put touch (by cases live <;> rfl)

def Both (c : TransferScope) (op : Op) (s : Live) (v : Live × Live) :=
  Edited c op s v.1 ∧ Edited c op s v.2

namespace Edits

theorem out (h : P x) : Ensures P (pure x) := (ensures_pure _).mpr h

theorem failed : Ensures P (throw msg) := ensures_throw _

theorem with_result {f : α → Result β} {action : Result α}
    (step : ∀ x, action = .ok x → Ensures P (f x)) : Ensures P (action >>= f) := ensures_bind.mpr step

theorem unchanged (good : Ensures (Edited c op s) success) :
    Ensures (Both c op s) (do return (← success,s)) := by
  apply with_result
  intro v h
  unfold Ensures at good
  exact out ⟨good v h,.refl⟩

theorem identical : Ensures (Both c op s) (pure (s,s)) := out ⟨.refl,.refl⟩

theorem through {v : Result α} {f : α → Result β} (h : Ensures mid v)
    (next : ∀ x, mid x → Ensures post (f x)) : Ensures post (v >>= f) := by
  apply with_result
  intro x hit
  unfold Ensures at h
  exact next x (h _ hit)

def Holds (P : α → Prop) : ForInStep α → Prop
  | .done x | .yield x => P x

theorem loop {xs : List α} {f : α → β → Result (ForInStep β)} (init : P base)
    (step : ∀ x ∈ xs, ∀ s, P s → Ensures (Holds P) (f x s)) : Ensures P (forIn xs base f) := by
  induction xs generalizing base with
  | nil => rw [List.forIn_nil]; exact out init
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply through (step x List.mem_cons_self _ init)
    intro action h
    cases action with
    | done _ => exact out h
    | yield _ => exact ih h (fun x hx => step x (List.mem_cons_of_mem _ hx))

theorem fold {xs : List α} {f : β → α → Result β} (init : P base)
    (step : ∀ x ∈ xs, ∀ s, P s → Ensures P (f s x)) : Ensures P (xs.foldlM f base) := by
  induction xs generalizing base with
  | nil => exact out init
  | cons x xs ih =>
    exact through (step x List.mem_cons_self _ init)
      (fun _ h => ih h (fun x hx => step x (List.mem_cons_of_mem _ hx)))

end Edits

theorem Edited.mark_all {xs : List Nat} (h : Edited c op s t) (needed : ∀ i ∈ xs, touches op i) (flag : Bool) :
    Edited c op s (xs.foldl (fun row i => Check.mark row i flag) t) := by
  induction xs generalizing t with
  | nil => exact h
  | cons i xs ih =>
    exact ih (h.mark (needed _ List.mem_cons_self) flag) (fun k mem => needed k (List.mem_cons_of_mem _ mem))

theorem Edited.positions {xs : List (Nat × Nat)} (h : Edited c op s t) (needed : ∀ entry ∈ xs, touches op entry.1) :
    Edited c op s (xs.foldl (fun row x => row.set! x.1 (.borrowed x.2)) t) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    exact ih (h.put (needed _ List.mem_cons_self) rfl) (fun k mem => needed k (List.mem_cons_of_mem _ mem))

end Vive.Core.Check.Flow
