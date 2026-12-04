-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Size

/-!
# Bounds on a single counter during one visit to a loop

Along a path the current word can retain its value while
acquiring tighter bounds, move strictly in the chosen
direction, or double while still possibly zero. A positive
floor after that last operation establishes strict growth.
Every accepted update respects wrapping word arithmetic.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

namespace WordBounds

abbrev width : Nat := 2^64

inductive Update where
  | same
  | test (lo hi : Nat)
  | add (delta : Nat)
  | sub (delta : Nat)
  | twice
  | floor (limit : Nat)
  | lost

def Update.permits (u : Update) (x y : Nat) :=
  match u with
  | .same => y = x
  | .test lo hi => y = x ∧ lo ≤ x ∧ x ≤ hi
  | .add d => y = (x+d) % width
  | .sub d => d ≤ x → y = x-d
  | .twice => y = (x+x) % width
  | .floor k => y = max x k
  | .lost => True

inductive State where
  | steady (lo hi : Nat)
  | doubled
  | strict
  | lost
  deriving DecidableEq

def distance (grows : Bool) (x : Nat) := if grows then width-x else x

def State.invariant (a : State) (grows : Bool) (n x : Nat) :=
  match a with
  | .steady lo hi => distance grows x = n ∧ lo ≤ x ∧ x ≤ hi
  | .doubled => grows ∧ (distance grows x < n ∨ (n = width ∧ x = 0))
  | .strict => distance grows x < n
  | .lost => True

def State.adjust (a : State) (grows : Bool) (u : Update) : State :=
  match u,a with
  | .same,_ => a
  | .test l h,.steady lo hi => .steady (max lo l) (min hi h)
  | .test ..,_ => a
  | .add d,.steady _ hi => if grows ∧ d > 0 ∧ hi+d < width then .strict else .lost
  | .sub d,.steady lo _ => if ¬grows ∧ d > 0 ∧ d ≤ lo then .strict else .lost
  | .twice,.steady lo hi =>
    if grows ∧ hi+hi < width then if lo > 0 then .strict else .doubled else .lost
  | .floor k,.doubled => if k > 0 then .strict else .lost
  | .floor _,.strict => if grows then .strict else .lost
  | _,_ => .lost

private theorem doubled {grows : Bool} (t : (State.steady lo hi).invariant grows n x)
    (h : Update.twice.permits x y) (safe : grows ∧ hi+hi < width) :
    (if lo > 0 then State.strict else .doubled).invariant grows n y := by
  obtain ⟨rfl,b⟩ := safe
  simp only [State.invariant,distance,↓reduceIte,Update.permits] at t h
  rw [Nat.mod_eq_of_lt (by omega)] at h
  split
  · change width-y < n
    omega
  · refine ⟨rfl,?_⟩
    change width-y < n ∨ (n = width ∧ y = 0)
    omega

theorem State.updated {a : State} {u : Update} (p : a.invariant grows n x) (h : u.permits x y) :
    (a.adjust grows u).invariant grows n y := by
  cases u with
  | same => cases h; exact p
  | lost => cases a <;> trivial
  | test lo hi =>
    obtain ⟨rfl,l,b⟩ := h
    cases a <;> try exact p
    simp only [adjust,invariant] at *
    omega
  | add d =>
    cases a <;> try trivial
    simp only [adjust]
    split
    next ok =>
      obtain ⟨rfl,_,_⟩ := ok
      simp only [invariant,distance,↓reduceIte,Update.permits] at p h ⊢
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    next => trivial
  | sub d =>
    cases a <;> try trivial
    simp only [adjust]
    split
    next ok =>
      have down : grows = false := Bool.eq_false_iff.mpr ok.1
      cases down
      change x = n ∧ _ ∧ _ at p
      have := h (show d ≤ x by omega)
      change y < n
      omega
    next => trivial
  | twice =>
    cases a <;> try trivial
    simp only [adjust]
    split
    next ok => exact WordBounds.doubled p h ok
    next => trivial
  | floor k =>
    change y = max x k at h
    cases a <;> try trivial
    case doubled =>
      obtain ⟨rfl,p⟩ := p
      simp only [adjust]
      split
      · change width-y < n
        change width-x < n ∨ (n = width ∧ x = 0) at p
        have : 0 < width := by decide
        omega
      · trivial
    case strict =>
      cases grows
      · trivial
      · change width-x < n at p
        change width-y < n
        omega

end WordBounds

end ViveProofs.Ownership.Termination
