-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Produced
import ViveProofs.Renderer.Motion.Facts
import ViveProofs.Renderer.Peeling.Writes

/-! An assignment to a uint64_t cell establishes a canonical word.
    A write to a different object retains its entire contents. -/
namespace ViveProofs.Renderer.Motion
namespace Writes
open Vive.C.Scalar Vive.C.Scalar.Motion
open Vive.C.Scalar.Peeling (target writes destination)
variable {a : Address} {i : Nat} {s t : State} {o : Object}

abbrev Kind (s : Store) (i : Nat) := Peeling.kinds s i = some .u64
abbrev Known (s : Store) (i : Nat) := ∃ n, s i = some (cell n)

abbrev Effect (pos : Option Nat) (i : Nat) (s t : Store) :=
  (pos = some i ∧ Known t i) ∨ (pos ≠ some i ∧ t i = s i)

theorem assigned (typed : Kind s.store i) (ran : s.write a o val = some t) :
    (target a o = some i ∧ t.store i = some (cell (Vive.Core.intWord val))) ∨
      (target a o ≠ some i ∧ t.store i = s.store i) := by
  unfold State.write at ran
  obtain ⟨c,old,rest⟩ := Option.bind_eq_some.mp ran
  cases valid : c.writable <;> simp [valid,guard] at rest
  · cases rest
  cases o with
  | temp _ => cases rest; exact .inr ⟨by simp [target],rfl⟩
  | outer p =>
    cases rest
    by_cases own : a p = i
    · subst i
      change s.store (a p) = some c at old
      have tag : c.ty = .u64 := by simpa [Kind,Peeling.kinds,old] using typed
      exact .inl ⟨rfl,by simp [cell,put,tag,u64_convert]⟩
    · exact .inr ⟨by simp [target,own],by simp [put,own]⟩

theorem updated (typed : Kind s.store i) (ran : s.write a o val = some t) :
    Effect (target a o) i s.store t.store :=
  (assigned typed ran).imp_left fun h => ⟨h.1,_,h.2⟩

abbrev Eligible (a : Address) (i : Nat) (label : String) (xs : List Action) (s : Store) :=
  Kind s i ∧ (Known s i ∨ writesBefore a i label xs)

structure Next (a : Address) (i : Nat) (label : String) (op : Action) (xs : List Action) (s : Store) : Prop where
  later : Eligible a i label xs s
  exit : destination op = some label → Known s i

private theorem posted (h : Known store i) : Next a i label op xs store := by
  obtain ⟨v,read⟩ := h
  exact ⟨⟨by simp [Kind,Peeling.kinds,read,cell],.inl ⟨v,read⟩⟩,fun _ => ⟨v,read⟩⟩

theorem transit (start : Eligible a i label (op::xs) src) (effect : Effect (writes a op) i src dst) :
    Next a i label op xs dst := by
  rcases effect with ⟨_,hit⟩ | ⟨other,eq⟩
  · exact posted hit
  rcases start.2 with ⟨value,here⟩ | future
  · exact posted ⟨value,eq.trans here⟩
  simp only [writesBefore,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at future
  obtain ⟨different,later⟩ := future.resolve_left other
  exact ⟨⟨by simpa only [Kind,Peeling.kinds,eq] using start.1,.inr later⟩,fun e => (different e).elim⟩

theorem stays (start : Eligible a i label (op::xs) src) (h : writes a op = none) : Next a i label op xs src :=
  transit start (.inr ⟨by simp [h],rfl⟩)

end Writes

end ViveProofs.Renderer.Motion
