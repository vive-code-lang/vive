-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Half.Feature
import ViveProofs.Arithmetic.Ambient.Half.Profile

/-!
# Numerical outcomes of the feature-selected C half adapter

For an enabled and admitted cast, the result-pointer store contains
the rounded encoding and the host state has the expected accumulated
flags. The relation admits a quiet payload for a NaN. When a
required exception is unmasked the numerical model has no ordinary
return. A disabled or out-of-range request returns false before the
cast, with the store and state intact. The compiler feature comes
from the active header binding. The target provides the declared
evaluation mode and conversion effects.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Half

open Vive.C.Floating.Header.Half (Binding)
open Vive.C.Floating.Ambient.Half (Adapter)
open Vive.C.Floating.Ambient (capture object)
open Vive.C.Scalar (Store)
open Vive.IEEE.Ambient (Supplied)
open Vive.IEEE.Ambient.Half (Cast)
open Arithmetic.Ambient (State)
open Arithmetic.Ambient.Half (Target input service convert eligible allows)
open Formula (Writable)

variable (b : Binding p cfg main half) (t : Target) {a : Adapter} (st : State)

theorem enabled : b.backend (convert t) = service t cfg.supported := by
  rw [b.available]
  simp [service,Vive.C.Floating.Header.Half.Compiler.supported]

def Outcome (t : Target) (op : Cast) (has : Bool) (xs : List UInt64) (s : Store) (st : State)
    (ok : Bool) (next : Store) (after : State) :=
  if eligible op has xs then
    ∃ y, convert t op (input op xs) st y after ∧ ok = true ∧ next = updated s op (some [y.toNat.toUInt64])
  else ok = false ∧ next = s ∧ after = st

theorem profiled_iff (valid : Supplied a.method.inputs xs) (arg : capture store 0 a.method.inputs = some xs)
    (dst : Writable store a.method.inputs.length a.method.outputs) :
    a.Run (b.backend (convert t)) store st ok next after ↔ Outcome t a.method cfg.supported xs store st ok next after := by
  rw [enabled b t,effects_iff arg dst]
  simp only [Arithmetic.Ambient.Half.exec_iff t st _ valid,Outcome]
  split
  · constructor
    · rintro ⟨_,⟨v,h,rfl⟩,rfl,rfl⟩
      exact ⟨v,h,rfl,rfl⟩
    · rintro ⟨v,h,rfl,rfl⟩
      exact ⟨_,⟨v,h,rfl⟩,rfl,rfl⟩
  · constructor
    · rintro ⟨_,⟨rfl,rfl⟩,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨none,⟨rfl,rfl⟩,rfl,rfl⟩

theorem ordinary (valid : Supplied a.method.inputs xs) (arg : capture store 0 a.method.inputs = some xs)
    (dst : Writable store a.method.inputs.length a.method.outputs) :
    (∃ ok next after, a.Run (b.backend (convert t)) store st ok next after) ↔
      (eligible a.method cfg.supported xs → allows t st a.method (input a.method xs)) := by
  rw [enabled b t,← Arithmetic.Ambient.Half.progress t st _ valid]
  constructor
  · rintro ⟨ok,next,after,h⟩
    obtain ⟨ys,exec,_,_⟩ := (effects_iff arg dst).mp h
    exact ⟨ys,after,exec⟩
  · rintro ⟨ys,after,exec⟩
    exact ⟨_,_,after,(effects_iff arg dst).mpr ⟨ys,exec,rfl,rfl⟩⟩

theorem cell (op : Cast) (v : BitVec op.dst) (store : Store) :
    updated store op (some [v.toNat.toUInt64]) 1 = some (object op.outputs.head! v.toNat.toUInt64) := by
  cases op <;> simp [updated,Cast.inputs,Cast.outputs,Formula.install,Vive.C.Scalar.put,List.head!]

end ViveProofs.Renderer.Floating.Ambient.Half
