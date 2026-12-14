-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Datum
import ViveProofs.Exports.Call
import ViveProofs.Renderer.Floating.Group.Worker

/-!
# A public result's typed Core slot and staged C object

A staged observation associates an optional result with the Core
status and its result slot. A successful observation carries the
actual typed value and its original bits. At the public boundary
`publish` specifies the complete caller store, including its exact
value on refusal. `forwarded` proves that the C wrapper reads the
worker's physical result object and publishes these bits.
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
open Renderer.Floating.Group (AtRoot observe Paired)
open Arithmetic.Floating (Prediction Completion)

variable {c : Public p root product links} {caller : Store} {xs : List Datum} {dst : Nat}

inductive Staged (i : Nat) (out : Slots) : Bool → Option Datum → Prop where
  | refusal : Staged i out false none
  | value (x : Datum) (slot : out[i]! = some x.value) : Staged i out true (some x)

theorem Staged.status (s : Staged i out ok val) : val.isSome = ok := by cases s <;> rfl

theorem Staged.unique (x : Staged i out ok a) (y : Staged i out ok b) : a = b := by
  cases x <;> cases y
  · rfl
  · rename_i a h b t
    rw [Datum.value_inj a b (Option.some.inj (h.symm.trans t))]

def publish (caller : Store) (dst : Nat) : Option Datum → Store
  | none => caller
  | some x =>
    let t := ((caller dst).map (·.ty)).getD x.carrier
    put caller dst ⟨t, some (x.encoded t).val, true⟩

def reports (caller : Store) (dst : Nat) (v : Option Datum) := Status.returned v.isSome (publish caller dst v)

abbrev Ready (c : Public p root product links) (dst : Nat) (caller : Store) := Writable c.adapter.destination dst caller

theorem preserves (v : Option Datum) (other : j ≠ dst) : publish caller dst v j = caller j := by
  cases v <;> simp [publish, put, other, Ne.symm other]

theorem observes (ready : Ready c dst caller) (x : Datum) :
    publish caller dst (some x) dst =
      some ⟨c.adapter.destination, some (x.encoded c.adapter.destination).val, true⟩ := by
  obtain ⟨_,target⟩ := ready
  simp [publish,put,target]

theorem carried (here : AtRoot c.image pc out state) (x : Datum) (slot : out[c.arity]! = some x.value) :
    let t := c.adapter.call.result
    state c.arity = some ⟨t, some (x.encoded t).val, true⟩ ∧ (x.encoded t).ty = t := by
  rw [CallInventory.value_eq_join] at slot
  have inside : c.arity < c.image.root.worker.params.length := by
    rw [Renderer.Floating.Group.count]
    exact (List.getElem?_eq_some_iff.mp c.signature.last).1
  have param := getElem?_pos c.image.root.worker.params c.arity inside
  obtain ⟨bits,value,rep⟩ := here.parameter param
  have actual := Option.join_eq_some.mp slot
  have ty := Renderer.Floating.Group.declared param c.signature.last
  rw [c.carrier] at ty
  have same := (Option.some.inj ty).symm
  rw [same] at value rep
  obtain ⟨kind,holds⟩ := rep x.value _ actual x.rep
  exact ⟨by rw [value,holds]; rfl,kind.symm⟩

private theorem encoded_public (x : Datum) (t : CType) (kind : (x.encoded t).ty = t) :
    let dst := Vive.C.Scalar.CType.published t
    dst.convert (x.encoded t).val = (x.encoded dst).val := by
  have fit : (x.encoded t).ty.Fits (x.encoded t).val := Renderer.Floating.Flow.physical_fits x.rep
  rw [kind] at fit
  cases t <;> try exact Renderer.convert_id fit
  case boolean =>
    cases x with
    | octet _ => contradiction
    | fp p _ => cases p <;> contradiction
    | word w =>
      have bits := Renderer.Floating.Flow.physical_bits .boolean (.word w) ⟨.u64,w.toNat⟩
      change intWord ((Datum.word w).encoded .boolean).val = intWord w.toNat at bits
      change Arithmetic.represent IntDomain.word.rep _ = (w.toNat : Int)
      rw [←Arithmetic.decode_encode,bits,Arithmetic.decode_exact _ _ (Renderer.word_range w)]

theorem boolean_destination (ready : Ready c dst caller) (flag : c.adapter.call.result = .boolean)
    (here : AtRoot c.image pc out state) (x : Datum) (slot : out[c.arity]! = some x.value) :
    ∃ b : Bool, publish caller dst (some x) dst = some ⟨.u64, some (if b then 1 else 0), true⟩ := by
  obtain ⟨_,kind⟩ := carried here x slot
  rw [flag] at kind
  have fit : (x.encoded .boolean).ty.Fits (x.encoded .boolean).val := Renderer.Floating.Flow.physical_fits x.rep
  rw [kind,Renderer.boolean_fits] at fit
  have dstTy : c.adapter.destination = .u64 := by simp [Vive.C.Floating.Adapter.destination,flag,Vive.C.Scalar.CType.published]
  have eq : CType.u64.convert (x.encoded .boolean).val = (x.encoded .u64).val := encoded_public x .boolean kind
  rw [observes ready,dstTy,←eq]
  rcases fit with h|h
  · exact ⟨false,by rw [h]; rfl⟩
  · exact ⟨true,by rw [h]; rfl⟩

theorem publishes (ready : Ready c dst caller) (here : AtRoot c.image pc out state) (x : Datum)
    (slot : out[c.arity]! = some x.value) :
    c.adapter.call.publish dst caller state c.adapter.destination = some (publish caller dst (some x)) := by
  obtain ⟨value,kind⟩ := carried here x slot
  obtain ⟨old, target⟩ := ready
  change state c.adapter.call.inputs.length = _ at value
  have convert : c.adapter.destination.convert (x.encoded c.adapter.call.result).val = (x.encoded c.adapter.destination).val :=
    encoded_public x _ kind
  simp [Vive.C.Scalar.Adapter.publish,value,target,convert,publish,guard]

theorem forwarded (ready : Ready c dst caller) (here : AtRoot c.image pc out state)
    (shape : Typed.Parameters p.records c.image.proc.decl (c.image.proc.decl.liveOnExit ok) out) :
    ∃ v, Staged c.arity out ok v ∧ c.adapter.finish dst caller (.returned ok state) = reports caller dst v := by
  cases ok with
  | false => exact ⟨none, .refusal, rfl⟩
  | true =>
    obtain ⟨value, held, typed⟩ := (shape _ _ c.signature.last).get c.signature.published
    obtain ⟨x,rfl⟩ := represented typed c.carrier
    refine ⟨some x, .value x held, ?_⟩
    simp only [Vive.C.Floating.Adapter.finish,Vive.C.Scalar.Adapter.finish, publishes ready here x held]
    rfl

end ViveProofs.Exports.Floating
