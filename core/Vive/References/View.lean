-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SystemBank

/-! A weak view locates a word by realm, bank, epoch and offset. Reads
and writes require a matching live owner row and the appropriate right. -/
namespace Vive.References
open Vive.System (Word Row)

inductive Right where | read | edit
  deriving DecidableEq, Repr

structure View where
  realm : Nat
  bank : Nat
  epoch : Nat
  offset : Word
  right : Right
  deriving DecidableEq, Repr

def capture (realm : Nat) (row : Row) (index : Word) (mode : Right) : Option View := do
  let .owner epoch cells := row.val | none
  if index.toNat < cells.size then return ⟨realm, row.bank, epoch, index, mode⟩ else none

def View.matches (v : View) (realm : Nat) (row : Row) : Bool :=
  match row.val with
  | .owner e cells => decide (v.realm = realm ∧ v.bank = row.bank ∧ v.epoch = e ∧ v.offset.toNat < cells.size)
  | _ => false

theorem matches_iff (v : View) (realm : Nat) (row : Row) :
    v.matches realm row = true ↔ v.realm = realm ∧ v.bank = row.bank ∧
      ∃ cells, row.val = .owner v.epoch cells ∧ v.offset.toNat < cells.size := by
  cases live : row.val <;> simp [View.matches, live, and_assoc, exists_and_left, eq_comm (a := v.epoch)]

/-- Capture succeeds exactly for a matching view at the requested offset with the requested right. -/
theorem capture_iff : capture realm row index mode = some v ↔
    v.offset = index ∧ v.right = mode ∧ v.matches realm row := by
  constructor
  · intro h
    cases live : row.val <;> simp [capture, live] at h
    obtain ⟨inside, rfl⟩ := h
    exact ⟨rfl, rfl, (matches_iff ..).mpr ⟨rfl, rfl, _, live, inside⟩⟩
  · rintro ⟨rfl, rfl, seen⟩
    obtain ⟨here, bank, cells, live, within⟩ := (matches_iff ..).mp seen
    simp [capture, live, within, ← here, ← bank]

theorem retired_fails {v : View} (good : System.Accounted row) (receipt : v.epoch ∈ row.receipts) :
    v.matches realm row = false := by
  rw [Bool.eq_false_iff, ne_eq, matches_iff]
  rintro ⟨_, _, cells, live, _⟩
  have unique := System.accounted_nodup good
  simp [live, System.Val.liveEpochs, receipt] at unique

theorem foreign_fails {v : View} (foreign : v.realm ≠ realm ∨ v.bank ≠ row.bank) :
    v.matches realm row = false := by
  rw [Bool.eq_false_iff, ne_eq, matches_iff]
  rintro ⟨here, bank, _⟩
  exact foreign.elim (· here) (· bank)

/-- A closed and immediately reallocated physical bank must reject the old
    descriptor even at an in-bounds offset in the new occupant. -/
theorem close_reuse {v : View} (good : System.Accounted row)
    (live : v.matches realm row = true) (close : row.close? = some closed)
    (openAgain : closed.alloc? n = some newRow) : v.matches realm newRow = false := by
  obtain ⟨_, _, old, val, _⟩ := (matches_iff ..).mp live
  have accounted := System.close_accounted good close
  simp [Row.close?, val] at close
  subst closed
  apply retired_fails (System.alloc_accounted accounted rfl openAgain)
  obtain rfl := Option.some.inj openAgain
  simp [Row.kill, val, System.Val.liveEpochs]

end Vive.References
