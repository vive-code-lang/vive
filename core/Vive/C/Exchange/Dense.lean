-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Machine
import Vive.Core.IndexedBuffer.Operations

/-! Relate initialized C leaves to arbitrary projections of the
logical values. An absent cell imposes no constraint on the bytes
of unused capacity. -/
namespace Vive.C.Exchange
open Compaction.Rearrange (Leaf Path)
abbrev Contents (α : Type) := Key → Option α

def offered (at_ : Nat → Option α) (item : Option α) : Contents α
  | some i => at_ i
  | none => item

def dense (xs : Array α) (other : Option α := none) := offered (fun i => xs[i]?) other

def Backed (t : Ports) (ps : List Path) (project : α → Path → β) (h : Heap β) (xs : Contents α) :=
  ∀ k x, xs k = some x → ∀ p ∈ ps, h (t.leaf k p) = some (project x p)

theorem Backed.initialized (m : Backed t ps project h xs) (has : xs i = some x) : Initialized t ps h i := by
  intro p ok
  rw [m i x has p ok]; rfl

theorem Backed.sweep (m : Backed t ps project h xs) (once : ps.Nodup) (i j : Key) :
    Backed t ps project (t.sweep ps i j h) (xs ∘ cross i j) := by
  intro k x has p ok
  rw [t.sweep_at ps once,if_pos ok]
  exact m _ _ has _ ok

def Reaches (t : Ports) (ps : List Path) (project : α → Path → β) (affected : Key → Prop)
    (action : Option (Heap β)) (h : Heap β) (xs : Contents α) :=
  ∃ next, action = some next ∧ Backed t ps project next xs ∧ Within t ps affected h next

theorem Backed.transfers {e : Compaction.Rearrange.Exchange} (m : Backed t e.paths project h xs) (once : e.paths.Nodup)
    (u : Points t s left i) (v : Points t s right j)
    (a : xs i = some x) (b : xs j = some y) {keys : Key → Prop} (one : keys i) (two : keys j) :
    Reaches t e.paths project keys (perform s h (e.leaves.map (assignment left right))) h (xs ∘ cross i j) :=
  ⟨_,perform_valid u v _ once (m.initialized a) (m.initialized b),m.sweep once i j,t.sweep_within one two e.paths h⟩

theorem swap_contents (xs : Array α) (hi : i < xs.size) (hj : j < xs.size) :
    dense (xs.swap i j) = dense xs ∘ cross (some i) (some j) := by
  funext k
  cases k with
  | none => rfl
  | some k =>
    simp only [Function.comp_apply,dense,offered,Array.getElem?_swap,cross,Option.some.injEq]
    by_cases eq : j=k
    · subst k; simp [hi]
    · by_cases same : i=k
      · subst k; simp [eq,Ne.symm eq,hj]
      · simp [eq,Ne.symm eq,same,Ne.symm same]

theorem offer_contents (xs : Array α) (y : α) (hi : i < xs.size) :
    dense (xs.set i y) (some xs[i]) = dense xs (some y) ∘ cross (some i) none := by
  funext k
  cases k with
  | none => simp [cross,dense,offered,hi]
  | some k =>
    simp [cross,dense,offered,Array.getElem?_set]
    by_cases same : i=k <;> simp_all [eq_comm]

def touched (i j k : Key) := k = i ∨ k = j

def span (first width : Nat) (key : Key) := ∃ i, key = some i ∧ first ≤ i ∧ i < first+width

def Agrees (t : Ports) (ps : List Path) (project : α → Path → β) (affected : Key → Prop)
    (yes no : String) (result : Option (String × Heap β)) (h : Heap β) : Option (Contents α) → Prop
  | none => result = some (no,h)
  | some values => ∃ next, result = some (yes,next) ∧ Backed t ps project next values ∧ Within t ps affected h next

theorem Block.success (test_ : b.guard_.eval s live = some true)
    (moved : Reaches t ps project keys (b.body.run s h) h xs) :
    Agrees t ps project keys b.yes b.no (Block.run b s live h) h (some xs) := by
  obtain ⟨n,run_,rest⟩ := moved
  exact ⟨n,by simp [run,test_,run_],rest⟩

theorem Block.refused (test_ : b.guard_.eval s live = some false) :
    Agrees t ps project keys b.yes b.no (Block.run b s live h) h none := by
  simp [run,test_,Agrees]

end Vive.C.Exchange
