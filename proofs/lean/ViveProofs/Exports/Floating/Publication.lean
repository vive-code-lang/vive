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
  | some x => put caller dst ⟨x.carrier, some x.bits, true⟩

def reports (caller : Store) (dst : Nat) (v : Option Datum) := Status.returned v.isSome (publish caller dst v)

abbrev Ready (c : Public p root product links) (dst : Nat) (caller : Store) := Writable c.adapter.call.result dst caller

theorem preserves (v : Option Datum) (other : j ≠ dst) : publish caller dst v j = caller j := by
  cases v <;> simp [publish, put, other, Ne.symm other]

theorem observes (v : Datum) : publish caller dst (some v) dst = some ⟨v.carrier, some v.bits, true⟩ := by
  simp [publish, put]

theorem carried (here : AtRoot c.image pc out state) (x : Datum) (slot : out[c.arity]! = some x.value) :
    ∃ cell, state c.arity = some cell ∧ cell.ty = x.carrier ∧ cell.contents = some (x.bits : Int) := by
  rw [CallInventory.value_eq_join] at slot
  have inside : c.arity < c.image.root.worker.params.length := by
    rw [Renderer.Floating.Group.count]
    exact (List.getElem?_eq_some_iff.mp c.signature.last).1
  have param := getElem?_pos c.image.root.worker.params c.arity inside
  obtain ⟨bits,value,rep⟩ := here.parameter param
  have actual := Option.join_eq_some.mp slot
  obtain ⟨_,holds⟩ := rep x.value _ actual x.rep
  have decl : c.image.proc.decl.slots[c.arity]? = some c.result := by
    rw [Proc.slots,List.getElem?_append_left (List.getElem?_eq_some_iff.mp c.signature.last).1]
    exact c.signature.last
  obtain ⟨y,kind,equal,_⟩ := represented (Renderer.Floating.Flow.shapedAt here.physical decl actual) c.carrier
  have ty := Renderer.Floating.Group.declared param c.signature.last
  rw [←kind,Datum.value_inj y x equal,x.mixedKind] at ty
  have same := (Option.some.inj ty).symm
  simp [same,Renderer.Floating.Flow.physical] at holds
  exact ⟨_,value,same,holds⟩

theorem publishes (ready : Ready c dst caller) (here : AtRoot c.image pc out state) (x : Datum)
    (slot : out[c.arity]! = some x.value) (carrier : x.carrier = c.adapter.call.result) :
    c.adapter.call.publish dst caller state = some (publish caller dst (some x)) := by
  obtain ⟨cell, value, type, holds⟩ := carried here x slot
  obtain ⟨old, target⟩ := ready
  change state c.adapter.call.inputs.length = _ at value
  have same := Renderer.convert_id x.fits
  simp [Vive.C.Scalar.Adapter.publish, value, type, holds, target, ← carrier, same, publish, guard]

theorem forwarded (ready : Ready c dst caller) (here : AtRoot c.image pc out state)
    (shape : Typed.Parameters p.records c.image.proc.decl (c.image.proc.decl.liveOnExit ok) out) :
    ∃ v, Staged c.arity out ok v ∧ c.adapter.call.finish dst caller (.returned ok state) = reports caller dst v := by
  cases ok with
  | false => exact ⟨none, .refusal, rfl⟩
  | true =>
    obtain ⟨value, held, typed⟩ := (shape _ _ c.signature.last).get c.signature.published
    obtain ⟨x, _, rfl, layout⟩ := represented typed c.carrier
    refine ⟨some x, .value x held, ?_⟩
    rw [Vive.C.Scalar.Adapter.finish, publishes ready here x held layout]
    rfl

end ViveProofs.Exports.Floating
