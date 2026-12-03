-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Operands
import ViveProofs.Arithmetic.Floating.Machine

/-!
# Correspondence between raw Core slots and C objects

A live numerical value is represented at its mapped C place with the
declared integer carrier and identical bits. Word arguments may include
the emitted widening cast. The representation invariant supplies all
source operands to the validated C expression, including a destination
used again as an operand.

A write to a distinct physical home preserves the correspondence of
the remaining slots. `Destination` specifies the required writable
object and carrier. `Separate` concerns different logical slots and
permits a write to the same slot that supplied an input.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core Native
open Vive.IEEE (Precision Raw)
open Vive.C.Scalar
open Vive.C.Floating (carrier)
open Native.ScalarC (Homes)
open Arithmetic.Floating (WordAt FloatAt write_some write_other)

abbrev lookup (addr : Address) (store : Store) := (State.enter [] store).lookup addr

def Represents (h : Homes) (addr : Address) (store : Store) (slots : Reference.Slots) :=
  ∀ i v n, slots[i]? = some (some v) → representation v = some n →
    ∃ place cell, h.place i = some place ∧ store (addr place) = some cell ∧
      cell.ty = n.ty ∧ cell.contents = some n.val

def Destination (h : Homes) (addr : Address) (store : Store) (i : Nat) (t : CType) :=
  ∃ place cell, h.place i = some place ∧ store (addr place) = some cell ∧ cell.ty = t ∧ cell.writable

def Separate (h : Homes) (addr : Address) (i : Nat) :=
  ∀ j x y, h.place i = some x → h.place j = some y → i ≠ j → addr x ≠ addr y

def install (addr : Address) (store : Store) (dst : Place) (v : Option Reference.Value) : Store :=
  match v.bind representation with
  | none => store
  | some n => put store (addr dst) ⟨n.ty, some n.val, true⟩

private theorem Represents.load (rep : Represents h addr store slots) (stored : slots[i]? = some (some v))
    (encoded : representation v = some n) :
    ∃ place, h.place i = some place ∧ Eval (lookup addr store) (.load (.outer place)) n.ty n.val := by
  obtain ⟨place, cell, home, found, ty, bits⟩ := rep i v n stored encoded
  exact ⟨place, home, by simp [Eval, Expr.eval, lookup, State.lookup, State.enter, found, bits, ty]⟩

theorem Represents.word (rep : Represents h addr store slots) (atSlot : WordAt slots arg w) :
    wordAt h (lookup addr store) arg w := by
  have fits : CType.u64.Fits w.toNat := fits_carrier .binary64 w.toNat_lt
  cases arg with
  | lit =>
    cases atSlot
    exact ⟨_, rfl, eval_literal fits⟩
  | reg i =>
    obtain ⟨place, home, eval⟩ := rep.load atSlot (n := ⟨.u64, w.toNat⟩) rfl
    unfold wordAt
    simp only [Homes.arg, home]
    by_cases wide : h.widen i
    · simp only [wide, ↓reduceIte]; exact ⟨_, rfl, eval_cast_eq eval fits⟩
    · simp only [wide, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, eval⟩

theorem Represents.float (rep : Represents h addr store slots) (atSlot : FloatAt slots p i x) :
    rawAt h (lookup addr store) p i x := by
  obtain ⟨place, home, eval⟩ := rep.load atSlot (n := ⟨carrier p, x.toNat⟩) rfl
  exact ⟨_, by simp [FloatingC.load, home], eval⟩

theorem Represents.inputs (rep : Represents h addr store slots) (input : Arithmetic.Floating.Inputs slots op pred) :
    Inputs h (lookup addr store) op pred := by
  cases input <;> constructor <;> first | exact rep.word (by assumption) | exact rep.float (by assumption)

theorem install_other (apart : addr dst ≠ i) (v : Option Reference.Value) : install addr store dst v i = store i := by
  unfold install
  cases v.bind representation <;> simp [put, apart]

theorem Represents.install (rep : Represents h addr store slots) (inside : dst < slots.size)
    (home : h.place dst = some place) (sep : Separate h addr dst) (v : Option Reference.Value) :
    Represents h addr (install addr store place v) (Arithmetic.Floating.write slots dst v) := by
  cases v with
  | none => exact rep
  | some val =>
    intro i datum n stored encoded
    by_cases same : dst = i
    · subst i
      rw [write_some slots inside] at stored
      cases stored
      exact ⟨place, ⟨n.ty, some n.val, true⟩, home, by simp [Floating.install, encoded, put], rfl, rfl⟩
    · rw [write_other slots same] at stored
      obtain ⟨other, cell, atSlot, found, ty, bits⟩ := rep i datum n stored encoded
      exact ⟨other, cell, atSlot, (install_other (sep i _ _ home atSlot same) _).trans found, ty, bits⟩

end ViveProofs.Renderer.Floating
