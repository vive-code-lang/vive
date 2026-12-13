-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Export
import ViveProofs.Renderer.Floating.Flow.Initial
import Vive.Core.Reference.Typing.Arguments

/-!
# Mixed public scalar values

The Reference frame distinguishes words, octets and raw IEEE encodings.
A word in a narrower C object carries the sign- or zero-extended
pattern. The wrapper receives the corresponding physical value.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Native.FloatingC.Export (Public Signature parameters intervals)
open Native.FloatingC.Flow (storage)
open Vive.C.Scalar (CType Store Status put)
open Vive.C.Floating (Worker Platform carrier)
open FrameOccupancy.Composition (Shaped layout Inputs)
open Renderer.Floating (representation initial fits_carrier)

inductive Datum where
  | word (bits : UInt64)
  | octet (bits : UInt8)
  | fp (p : Precision) (bits : Raw p)
  deriving Repr

def Datum.ty : Datum → Ty
  | .word _ => .word
  | .octet _ => .octet
  | .fp p _ => .fp p

def Datum.value : Datum → Reference.Value
  | .word w => .word w
  | .octet b => .octet b
  | .fp p bits => .fp p bits

def Datum.bits : Datum → Nat
  | .word w => w.toNat
  | .octet b => b.toNat
  | .fp _ raw => raw.toNat

def Datum.carrier : Datum → CType
  | .word _ => .u64
  | .octet _ => .fixed IntDomain.octet.rep
  | .fp p _ => Vive.C.Floating.carrier p

def Datum.encoded (x : Datum) (t : CType) :=
  Renderer.Floating.Flow.physical t x.value ⟨x.carrier,x.bits⟩

def actuals (inputs : List Vive.C.Scalar.Variable) (xs : List Datum) :=
  inputs.zipWith (fun v x => (x.encoded v.ty).val) xs

def slots (xs : List Datum) := (xs.map (some ∘ Datum.value)).toArray.push none

def payloadKind : Ty → Ty
  | .boolean => .word
  | .integer d => if d.storage == .octet then .octet else .word
  | t => t

theorem payload_layout (t : Ty) : layout rs (payloadKind t) = layout rs t := by
  cases t <;> try rfl
  case integer d =>
    by_cases octet : d.storage == .octet <;> simp [payloadKind,layout,FrameOccupancy.Composition.Layout.integer,octet]

structure Payloads (types : List Ty) (xs : List Datum) : Prop where
  kinds : xs.map Datum.ty = types.map payloadKind
  canonical : ∀ (i : Nat) t u, types[i]? = some t → xs[i]? = some (.word u) →
    Renderer.Floating.Flow.Canonical t u

def within (types : List Ty) (xs : List Datum) : Bool :=
  (intervals types).all fun (d,i) => xs[i]?.any fun x => d.contains (d.rep.decode (intWord x.bits))

structure Offered (types : List Ty) (xs : List Datum) : Prop extends Payloads types xs where
  allowed : within types xs

theorem interval_at (hit : (d,i) ∈ intervals types) :
    ∃ t, types[i]? = some (.integer t) ∧ t.storage = d := by
  obtain ⟨⟨t,j⟩,mem,pair⟩ := List.mem_filterMap.mp hit
  cases t <;> try contradiction
  case integer t =>
    cases Option.some.inj pair
    exact ⟨_,List.mem_zipIdx_iff_getElem?.mp mem,rfl⟩

abbrev Accepted (d : Proc) (arity : Nat) := Offered (parameters d arity)

theorem Offered.ofTypes (same : xs.map Datum.ty = types) : Offered types xs := by
  subst types
  refine ⟨⟨?_,?_⟩,?_⟩
  · have eq : payloadKind ∘ Datum.ty = Datum.ty := by funext x; cases x <;> rfl
    rw [List.map_map,eq]
  · intro i t w hit arg
    rw [List.getElem?_map,arg] at hit
    change some Ty.word = some t at hit
    cases Option.some.inj hit
    trivial
  · apply List.all_eq_true.mpr
    rintro ⟨d,i⟩ hit
    obtain ⟨_,read,_⟩ := interval_at hit
    rw [List.getElem?_map] at read
    obtain ⟨x,_,kind⟩ := Option.map_eq_some.mp read
    cases x <;> contradiction

theorem Datum.shaped (x : Datum) : Shaped rs (layout rs x.ty) x.value := by
  cases x <;> constructor

theorem Datum.value_inj (x y : Datum) (eq : x.value = y.value) : x = y := by
  cases x <;> cases y <;> cases eq <;> rfl

@[simp] theorem Datum.rep (x : Datum) : representation x.value = some ⟨x.carrier,x.bits⟩ := by cases x <;> rfl

theorem Datum.fits (x : Datum) : x.carrier.Fits (x.bits : Int) :=
  Renderer.Floating.representation_fits x.rep

theorem Datum.kind (x : Datum) : storage x.ty = some x.carrier := by cases x <;> rfl

theorem represented (held : Shaped rs (layout rs t) v) (type_ : storage t = some k) :
    ∃ x : Datum, x.value = v := by
  obtain ⟨_,encoded,_⟩ := Renderer.Floating.Flow.encodable held type_
  cases v <;> try contradiction
  case word => exact ⟨.word _,rfl⟩
  case octet => exact ⟨.octet _,rfl⟩
  case fp => exact ⟨.fp _ _,rfl⟩

theorem slot_join (xs : List Datum) (i : Nat) : (slots xs)[i]?.join = xs[i]?.map Datum.value := by
  unfold slots
  rw [Array.getElem?_push]
  by_cases h : i = xs.length
  · simp [h, List.getElem?_eq_none (Nat.le_refl xs.length)]
  · simp [h, List.getElem?_map]
    cases xs[i]? <;> rfl

end ViveProofs.Exports.Floating
