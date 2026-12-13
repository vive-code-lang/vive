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

abbrev Ready (c : Public p root product links) (dst : Nat) (caller : Store) := Writable c.adapter.call.result dst caller

theorem preserves (v : Option Datum) (other : j ≠ dst) : publish caller dst v j = caller j := by
  cases v <;> simp [publish, put, other, Ne.symm other]

theorem observes (ready : Ready c dst caller) (x : Datum) :
    publish caller dst (some x) dst =
      some ⟨c.adapter.call.result, some (x.encoded c.adapter.call.result).val, true⟩ := by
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

theorem publishes (ready : Ready c dst caller) (here : AtRoot c.image pc out state) (x : Datum)
    (slot : out[c.arity]! = some x.value) :
    c.adapter.call.publish dst caller state = some (publish caller dst (some x)) := by
  obtain ⟨value,kind⟩ := carried here x slot
  obtain ⟨old, target⟩ := ready
  change state c.adapter.call.inputs.length = _ at value
  have fit : (x.encoded c.adapter.call.result).ty.Fits (x.encoded c.adapter.call.result).val :=
    Renderer.Floating.Flow.physical_fits x.rep
  rw [kind] at fit
  simp [Vive.C.Scalar.Adapter.publish,value,target,Renderer.convert_id fit,publish,guard]

theorem forwarded (ready : Ready c dst caller) (here : AtRoot c.image pc out state)
    (shape : Typed.Parameters p.records c.image.proc.decl (c.image.proc.decl.liveOnExit ok) out) :
    ∃ v, Staged c.arity out ok v ∧ c.adapter.call.finish dst caller (.returned ok state) = reports caller dst v := by
  cases ok with
  | false => exact ⟨none, .refusal, rfl⟩
  | true =>
    obtain ⟨value, held, typed⟩ := (shape _ _ c.signature.last).get c.signature.published
    obtain ⟨x,rfl⟩ := represented typed c.carrier
    refine ⟨some x, .value x held, ?_⟩
    rw [Vive.C.Scalar.Adapter.finish, publishes ready here x held]
    rfl

end ViveProofs.Exports.Floating
