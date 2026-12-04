-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Format

/-!
# Locating a declared lane

A contract locates a role in the public vector and may project
fields or a stored reference. Replacing the slot access with the
lexical expression for that lane gives the same value in the tape.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

inductive Place where
  | slot (i : Nat)
  | field (base : Place) (i : Nat)
  | deref (base : Place)
  deriving Repr, DecidableEq, Inhabited

def fieldAt (i : Nat) : Option Value → Option Value
  | some (.record fs) => fs[i]?
  | _ => none

def targetOf : Option Value → Option Value
  | some (.reference x) => some x
  | _ => none

def Place.read (slots : Slots) : Place → Option Value
  | .slot i => slots[i]!
  | .field p i => fieldAt i (p.read slots)
  | .deref p => targetOf (p.read slots)

def Place.atom (xs : Nat → Atom) : Place → Atom
  | .slot i => xs i
  | .field p i => .field (p.atom xs) i
  | .deref p => .deref (p.atom xs)

theorem field_val (t : Atom) : (Atom.field t i).value env = fieldAt i (t.value env) := by
  simp only [Atom.value]
  cases t.value env with
  | none => rfl
  | some v => cases v <;> rfl

theorem deref_val (t : Atom) : (Atom.deref t).value env = targetOf (t.value env) := by
  simp only [Atom.value]
  cases t.value env with
  | none => rfl
  | some v => cases v <;> rfl

theorem Place.eval {xs : Nat → Atom} {s : Slots} (access : ∀ i, Atom.value env (xs i) = s[i]!) (p : Place) :
    Atom.value env (p.atom xs) = p.read s := by
  induction p with
  | slot i => exact access i
  | field t _ ih => simp [atom,read,field_val,ih]
  | deref t ih => simp [atom,read,deref_val,ih]

def Agrees (p : Profile Place) (owner : Nominal) (s : Slots) := p.holds owner (Place.read s)

def instantiate (xs : Nat → Atom) (p : Profile Place) : Profile Atom := p.place (Place.atom xs)

def Satisfies (p : Profile Atom) (owner : Nominal) (env : Tape) := p.holds owner (Atom.value env)

theorem instantiate_iff {xs : Nat → Atom} {s : Slots} (ok : ∀ i, Atom.value env (xs i) = s[i]!) :
    Satisfies (instantiate xs p) owner env ↔ Agrees p owner s := by
  unfold instantiate Satisfies Agrees
  rw [Profile.placed]
  have same : Atom.value env ∘ Place.atom xs = Place.read s := funext (Place.eval ok)
  rw [same]

def lane (out : Exact.Packet) (i : Nat) := if out.shape.active i then out.value i else Atom.vacant

theorem lane_value (out : Exact.Packet) (env : Tape) (i : Nat) :
    (lane out i).value env = (out.values env)[i]! := by
  by_cases bound : i < out.shape.projection.size
  · rw [getElem!_pos (out.values env) i (by simpa [Exact.Packet.values] using bound)]
    cases h : out.shape.active i <;> simp [lane,Exact.Packet.values,h,Atom.value]
  · rw [getElem!_neg (out.values env) i (by simpa [Exact.Packet.values] using bound)]
    simp [lane,Exact.Shape.active,Exact.Projection.contains,bound,Atom.value]
    rfl

end Vive.Compiler.Correspondence.Lexical.Owned.Results
