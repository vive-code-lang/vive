-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Export
import ViveProofs.Renderer.Floating.Entry
import Vive.Core.Reference.Typing.Arguments

/-!
# Public word carriers and typed floating encodings

Each argument is either a word or a precision-indexed raw
encoding. Its unsigned payload is the corresponding public C
argument after argument conversion. The type equality in
`Accepted` identifies the legal input vectors for an actual
signature. Every encoding of the indicated widths is available,
including signaling NaNs.

The value/representation lemmas apply at both entry and return.
The scalar C storage constructor initializes exactly the physical
worker objects used by the typed flow proof.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Native.FloatingC.Export (Public Signature parameters)
open Native.FloatingC.Workers (storage)
open Vive.C.Scalar (CType Store Status put)
open Vive.C.Floating (Worker Platform carrier)
open FrameOccupancy.Composition (Shaped layout Inputs)
open Renderer.Floating (representation initial fits_carrier)

inductive Datum where
  | word (bits : UInt64)
  | fp (p : Precision) (bits : Raw p)
  deriving Repr

def Datum.ty : Datum → Ty
  | .word _ => .word
  | .fp p _ => .fp p

def Datum.value : Datum → Reference.Value
  | .word w => .word w
  | .fp p bits => .fp p bits

def Datum.bits : Datum → Nat
  | .word w => w.toNat
  | .fp _ raw => raw.toNat

def Datum.carrier : Datum → CType
  | .word _ => .u64
  | .fp p _ => Vive.C.Floating.carrier p

def actuals (xs : List Datum) := xs.map (fun x => (x.bits : Int))
def slots (xs : List Datum) := (xs.map (some ∘ Datum.value)).toArray.push none

abbrev Accepted (d : Proc) (arity : Nat) (xs : List Datum) := xs.map Datum.ty = parameters d arity

theorem Datum.shaped (x : Datum) : Shaped rs (layout rs x.ty) x.value := by
  cases x <;> constructor

theorem Datum.value_inj (x y : Datum) (eq : x.value = y.value) : x = y := by
  cases x <;> cases y <;> cases eq <;> rfl

theorem Datum.fits (x : Datum) : x.carrier.Fits (x.bits : Int) := by
  cases x with
  | word w => exact fits_carrier .binary64 w.toNat_lt
  | fp p bits => exact fits_carrier p bits.isLt

@[simp] theorem Datum.rep (x : Datum) : representation x.value = some ⟨x.carrier, x.bits⟩ := by cases x <;> rfl

theorem Datum.kind (x : Datum) : storage x.ty = some x.carrier := by cases x <;> rfl

theorem represented (held : Shaped rs (layout rs t) v) (type_ : storage t = some k) :
    ∃ x : Datum, x.ty = t ∧ x.value = v ∧ x.carrier = k := by
  cases t <;> try contradiction
  · cases held
    exact ⟨.word _, rfl, rfl, Option.some.inj type_⟩
  · cases held
    exact ⟨.fp _ _, rfl, rfl, Option.some.inj type_⟩

theorem slot_join (xs : List Datum) (i : Nat) : (slots xs)[i]?.join = xs[i]?.map Datum.value := by
  unfold slots
  rw [Array.getElem?_push]
  by_cases h : i = xs.length
  · simp [h, List.getElem?_eq_none (Nat.le_refl xs.length)]
  · simp [h, List.getElem?_map]
    cases xs[i]? <;> rfl

theorem prepared (w : Worker) (xs : List Datum) : w.storage (actuals xs) = initial w (slots xs) := by
  funext i
  simp only [initial, Vive.C.Scalar.Worker.storage, actuals, List.getElem?_map, slot_join]
  cases xs[i]? <;> simp

end ViveProofs.Exports.Floating
