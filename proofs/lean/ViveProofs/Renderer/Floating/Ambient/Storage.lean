-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Execution

/-!
# Turning typed parameter objects into an ambient frame

For an incoming scalar the object in parameter order contains its
integer representation. The initial contents of the writable output
object are arbitrary. These per-position facts establish both sides
of the operand correspondence needed by the execution theorem.
-/

namespace ViveProofs.Renderer.Floating.Ambient

open Vive.IEEE.Ambient
open Vive.Core.Reference.Ambient
open Vive.C.Scalar (Store)
open Vive.C.Floating.Ambient
open Arithmetic.Ambient

def Occupied (s : Store) (i : Nat) (port : Port) (w : UInt64) :=
  ∃ write, s i = some ⟨storage port, some w.toNat, write⟩

def Incoming (s : Store) (i : Nat) (ps : List Port) (xs : List UInt64) :=
  ∀ (j : Nat) p x, ps[j]? = some p → xs[j]? = some x → Occupied s (i+j) p x

private theorem fetch_eq (h : Occupied s i p w) (fit : w.toNat < 2^p.width) :
    fetch s p i = some w := by
  obtain ⟨_,h⟩ := h
  simp [fetch, h, fit, guard]

theorem capture_eq (h : Supplied ps xs) (stored : Incoming s i ps xs) :
    capture s i ps = some xs := by
  induction ps generalizing i xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons p ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have first := fetch_eq (stored 0 p x rfl rfl) h.1
      simp only [Nat.add_zero] at first
      have rest := ih h.2 (show Incoming s (i+1) ps xs by
        intro n q y qp xy
        rw [show i+1+n = i+(n+1) by omega]
        exact stored (n+1) q y qp xy)
      simp [capture,first,rest]

theorem ready (h : Supplied op.inputs xs) (read : Incoming store 0 op.inputs xs)
    (output : store op.inputs.length = some ⟨storage op.output,bits_,true⟩) :
    Ready op (frame op xs none) store xs :=
  ⟨(frame_iff op).mpr ⟨h,rfl⟩, capture_eq h read, ⟨_,output⟩⟩

end ViveProofs.Renderer.Floating.Ambient
