-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Vacancy.Words
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Vacancy

open Resident.Stable (Indices)
open Resident.Stable.Scratch (fresh permits grant deny size_fresh retire)
open Resident.KeySort.Planning (identity)
open Traversal

namespace Allocation

open Range (can next_)

def slots (n : Nat) := Value.indexed 0 (Array.replicate n none)
def reserved (m : Memory) (n : Nat) := if n = 0 then m else {m with attempts := m.attempts+1,held:=m.held+n}

theorem yes (ok : can pol m n) : Reference.request pol m n = (true,reserved m n) := by
  rcases ok with rfl | ⟨fit,allowed⟩
  · rfl
  · by_cases eq : n=0 <;> simp [reserved,Reference.request,eq,fit,allowed]

theorem no (ok : ¬can pol m n) : Reference.request pol m n = (false,deny m) := by
  have nz : n≠0 := fun h => ok (.inl h)
  have miss : (decide (m.held + n ≤ pol.maxElements) && pol.denyAttempt != some m.attempts) = false := by
    cases h : (decide (m.held+n ≤ pol.maxElements) && pol.denyAttempt != some m.attempts)
    · rfl
    · exact (ok (.inr (by simpa [permits] using h))).elim
  simp [Reference.request,nz,miss,deny]

theorem owner (site : q.code[pc]? = some (.step (.alloc dst count) y z))
    (read : readArg (packed r s) count = .ok n.toUInt64) (fit : n < UInt64.size)
    (yes : can pol m n → At p pol q r y (next_ m n) (Bank.set s dst (fresh m n).slot) P)
    (no : ¬can pol m n → At p pol q r z (deny m) s P) : At p pol q r pc m s P := by
  by_cases eq : n=0
  · subst n
    exact Resident.KeySort.Planning.zero site read (yes (.inl rfl))
  · refine Resident.Stable.Scratch.allocate site read (Nat.pos_of_ne_zero eq) fit ?_ ?_
    · intro h; simpa [next_,eq] using yes (.inr h)
    · intro h; exact no (by simp [can,eq,h])

theorem table (site : q.code[pc]? = some (.step (.sinit dst count) y z))
    (read : readArg (packed r s) count = .ok n.toUInt64) (fit : n < UInt64.size)
    (opened : can pol m n → At p pol q r y (reserved m n) (Bank.set s dst (some (slots n))) P)
    (bad : ¬can pol m n → At p pol q r z (deny m) s P) : At p pol q r pc m s P := by
  by_cases h : can pol m n
  · refine At.advance site (ok:=true) ?_ (opened h)
    simp [runOp,read,UInt64.toNat_ofNat_of_lt' fit,yes h,slots,packed_set,-Array.set!_eq_setIfInBounds,
      bind,Except.bind,pure,Except.pure]
  · refine At.advance site (ok:=false) ?_ (bad h)
    simp [runOp,read,UInt64.toNat_ofNat_of_lt' fit,no h,bind,Except.bind,pure,Except.pure]

abbrev nodeMem (m : Memory) (n : Nat) := next_ m (Words.words n)
abbrev linkMem (m : Memory) (n : Nat) := next_ (nodeMem m n) n
abbrev slotMem (m : Memory) (n : Nat) := reserved (linkMem m n) n
abbrev nodes (m : Memory) (n : Nat) := fresh m (Words.words n)
abbrev links (m : Memory) (n : Nat) := fresh (nodeMem m n) n
abbrev active (n : Nat) := decide (n ≠ 0)
abbrev fields (m : Memory) (n : Nat) := Vacancy.fields (nodes m n) (links m n) (Array.replicate n none) (active n)
abbrev image (m : Memory) (n : Nat) := Value.record (fields m n)

def model (m : Memory) (n : Nat) (fit : n < UInt64.size) (ok : Words.fits n) : Storage where
  slots := .fresh n fit
  nodes := nodes m n
  links := links m n
  allocated := active n
  words := by rw [size_fresh]; exact Words.allowed ok
  capacity := by rw [size_fresh]; exact fit
  unused := by intro h; have eq : n=0 := by simpa [active] using h
               simp [nodes,eq,Words.words]
  rooted := by
    intro h
    have low := Words.enough (of_decide_eq_true h)
    refine ⟨by rw [size_fresh]; exact low,?_,?_⟩ <;>
      simp [nodes,fresh,Indices.map,Resident.Stable.index,show 20 < Words.words n by omega,show 30 < Words.words n by omega]

def eligible (pol : RunPolicy) (m : Memory) (n : Nat) :=
  Words.fits n ∧ can pol m (Words.words n) ∧ can pol (nodeMem m n) n ∧ can pol (linkMem m n) n

inductive Receipt (pol : RunPolicy) (m : Memory) (n : Nat) : Bool → Memory → Prop where
  | overflow (tooLarge : ¬Words.fits n) : Receipt pol m n false m
  | noNodes (size : Words.fits n) (no : ¬can pol m (Words.words n)) : Receipt pol m n false (deny m)
  | noLinks (size : Words.fits n) (yes : can pol m (Words.words n)) (no : ¬can pol (nodeMem m n) n) :
      Receipt pol m n false (retire (nodes m n) (deny (nodeMem m n)))
  | noSlots (size : Words.fits n) (yes : can pol m (Words.words n)) (got : can pol (nodeMem m n) n)
      (no : ¬can pol (linkMem m n) n) :
      Receipt pol m n false (retire (nodes m n) (retire (links m n) (deny (linkMem m n))))
  | made (success : eligible pol m n) : Receipt pol m n true (slotMem m n)

theorem Receipt.success (h : Receipt pol m n ok out) : ok = true ↔ eligible pol m n := by
  cases h <;> simp_all [eligible]; omega

theorem Receipt.zero (h : Receipt pol m 0 ok out) : ok = true ∧ out = identity (identity m) := by
  have success : eligible pol m 0 := ⟨by decide,.inl rfl,.inl rfl,.inl rfl⟩
  have eq := h.success.mpr success
  cases eq
  cases h
  exact ⟨rfl,rfl⟩

theorem Receipt.valid (h : Receipt pol m n true out) (fit : n < UInt64.size) (pr : StructuralKeys.Plan) :
    ∃ a : Arena, Valid a ∧ a.object = image m n ∧ a.projection = pr ∧ a.n = 0 ∧ a.cells.size = n ∧
      a.links.size = n ∧ a.nodes.size = Words.words n := by
  let a := model m n fit (h.success.mp rfl).1
  exact ⟨a.model pr,a.valid pr,rfl,rfl,rfl,Array.size_replicate,size_fresh,size_fresh⟩

end Allocation

end Vacancy

end ViveProofs.Libraries.BTree
