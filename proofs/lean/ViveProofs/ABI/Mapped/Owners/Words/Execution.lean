-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Words.Bundle
import ViveProofs.ABI.Mapped.Owners.Words.Status

/-! The wrapper's range checks precede the managed worker invocation.
On an admitted call, the target graph agrees with its complete C
function on the packet and the allocation ledger at every budget. -/
namespace ViveProofs.ABI.Mapped.Owners.Words

open Vive.Core Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Space Cells)
open Vive.C.Mapped.Owners (Allocator Ledger)
open Vive.C.Scalar (TupleAdapter TupleResult Destinations Store)
open Vive.Compiler.Rendered.Owners (Form Image)
open Vive.Compiler.ValueABI (entryArgs)
open Vive.Compiler.ValueABI.Rendered (Schema)
open ABI.Mapped.Bodies (Holds)

variable {s : Schema} {graph : Checked} {name : String} {style : Bool} {output : Result Vive.C.Export}
variable (im : Image s graph name style output)
variable {xs : List UInt64} {dst : Destinations} {caller : Store} {policy : RunPolicy}
variable {alloc : Allocator} {mem : Memory} {fuel : Nat}

abbrev wrapper := im.public_.adapter
abbrev unit := unitInventory im.selected.target im.product.unit
abbrev context := im.selected.body.cert.root
abbrev logical (p : Checked) (q : CheckedProc) (s : Schema) (xs : List UInt64) (policy : RunPolicy)
    (mem : Memory) (fuel : Nat) := exec p policy fuel (Reference.Machine.frame q (arguments s xs)) [] mem

def target (xs : List UInt64) (policy : RunPolicy) (mem : Memory) (fuel : Nat) :=
  logical im.selected.target (context im).proc s xs policy mem fuel

def source (xs : List UInt64) (policy : RunPolicy) (mem : Memory) (fuel : Nat) := logical graph im.proc s xs policy mem fuel

def start (xs : List UInt64) : Vive.C.Mapped.Owners.State :=
  (Body.start (unit im).unit (wrapper im).target (Vive.C.Mapped.Words.supplied xs),{})

def Synchronized (policy : RunPolicy) (alloc : Allocator) (xs : List UInt64) (fuel : Nat) :=
  Compatible policy alloc Vive.C.Mapped.Owners.vacant (unit im).unit fuel (start im xs)

theorem policy_synchronized (fits : Realizable policy) : Synchronized im policy (policyAllocator policy) xs fuel := controlled fits

private def native (alloc : Allocator) (xs : List UInt64) (fuel : Nat) :=
  Vive.C.Mapped.Owners.run .specified alloc .specified Vive.C.Mapped.Owners.vacant (unit im).unit fuel (start im xs)

private def publish (dst : Destinations) (caller : Store) (value : Vive.C.Mapped.Owners.State) :=
  ((wrapper im).finish dst caller (Vive.C.Mapped.Words.status value.1),value.2)

private theorem invoke (ok : Vive.C.Mapped.Words.admit (wrapper im) xs dst = some take) :
    Vive.C.Mapped.Owners.words im.product xs dst caller alloc fuel =
      some (if take then publish im dst caller (native im alloc xs fuel) else ((wrapper im).refused caller,{})) := by
  have body := (Inventory.contains im.selected.body.cert.selected).2
  change Body.find (Body.parseUnit im.product.unit.definitions (Body.products im.product.unit.declarations))
    im.public_.adapter.target = some im.selected.body.cert.root.worker at body
  change Vive.C.Mapped.Words.admit im.public_.adapter xs dst = _ at ok
  have calls := im.selected.body.form.1
  cases take <;>
    simp [Vive.C.Mapped.Owners.words,Vive.C.Mapped.Words.invoke,im.last,im.public_.parsed,body,calls,guard,ok,
      wrapper,publish,native,start,unit,unitInventory,withSchema,Vive.C.Mapped.Owners.worker]

theorem refusal (bad : ¬Tuple.DestinationsOK (wrapper im) dst) :
    Vive.C.Mapped.Owners.words im.product xs dst caller alloc fuel = some (Tuple.declined style s.width caller,{}) := by
  have no : (wrapper im).ranges.all (·.passes dst) = false := Bool.eq_false_iff.mpr (mt (Tuple.range_decision _ im.public_.shape.ranges).mp bad)
  have h := admit (xs := xs) (dst := dst) im.public_.shape
  change Vive.C.Mapped.Words.admit (wrapper im) xs dst = some ((wrapper im).ranges.all _) at h
  rw [no] at h
  simp [invoke im h,wrapper,Tuple.Shape.refused im.public_.shape,Tuple.declined]

variable (ok : Tuple.DestinationsOK (wrapper im) dst) (objects : Tuple.Objects (wrapper im) dst caller)
variable (empty : Paired {} mem) (size : xs.length = s.arity)
include ok objects empty size

theorem correspondence (sync : Synchronized im policy alloc xs fuel) :
    ∃ actual, Vive.C.Mapped.Owners.words im.product xs dst caller alloc fuel = some actual ∧
      Agreement style dst caller s.arity s.width (target im xs policy mem fuel) actual := by
  let b := im.selected.body
  obtain ⟨sz,slot⟩ := frame (schema := (unit im).schema) (mem := mem) (space := Vive.C.Mapped.Owners.vacant) b.form.2.1.1 b.form.2.2 size
  have spec := bundle b.cert b.form.2.1 empty sz slot sync
  change Status (unit im).schema _ _ mem (target im xs policy mem fuel) (native im alloc xs fuel) at spec
  have ran := invoke (caller := caller) (alloc := alloc) (fuel := fuel) im ((admission (xs := xs) im.public_.shape).mpr ok)
  refine ⟨_,ran,?_⟩
  generalize native im alloc xs fuel = run_ at *
  obtain ⟨state,book⟩ := run_
  cases state with
  | undefined | trapped => contradiction
  | running _ _ _ => exact .running spec
  | returned _ _ =>
    obtain ⟨_,_,logical,done⟩ := spec
    exact .done done.paired done.closed (publishes b.form.2.2 im.public_.shape done.held logical objects ok)

end ViveProofs.ABI.Mapped.Owners.Words
