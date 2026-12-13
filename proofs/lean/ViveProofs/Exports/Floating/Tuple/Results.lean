-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Tuple.Inputs
import ViveProofs.ABI.Tuple.Call
import ViveProofs.Exports.Floating.Datum

/-!
# Reading the declared result fields from the worker

A successful exit provides an initialized source word and an equal
unsigned C cell at each result position. The relevant source indices
lie inside the public observation that the optimizer preserves. The
tuple adapter can therefore collect the staged C fields in order.
-/

namespace ViveProofs.Exports.Floating.Tuple

open Vive.Core Reference
open Vive.Compiler.RenderedFloating.Hosted (TupleHeader IssuedTuple)
open Renderer.Floating.Hosted (ReturnedAt visible visible_at)
open Renderer.Floating.Group (count)
open ABI.Tuple (Complete word values declined)
open Vive.C.Scalar (TupleResult TupleAdapter Store Destinations)

variable {p : Checked} {prod : Vive.C.Export} {root : String} {out : Result Vive.C.Export}
variable (c : IssuedTuple p root out)

private theorem field (h : ReturnedAt c.image true s work) (i : Nat) (lo : c.header.inputs ≤ i)
    (hi : i < c.image.proc.decl.args.length) :
    ∃ x, (visible c.image.proc.decl s)[i]? = some (some (.word x)) ∧ TupleAdapter.read work i = some (x.toNat : Int) := by
  obtain ⟨pc,hit,here⟩ := h
  have slot := getElem?_pos c.image.proc.decl.args i hi
  obtain ⟨ty,_,live⟩ := mode c.frame slot
  obtain ⟨val,present,shape⟩ := (here.outputs hit i _ slot).get (live lo)
  rw [ty] at shape
  cases shape
  rename_i x
  have seen := (visible_at hi).trans present
  rw [CallInventory.value_eq_join] at seen present
  refine ⟨x,Option.join_eq_some.mp seen,?_⟩
  have inside : i < c.image.root.worker.params.length := (count _).symm ▸ hi
  have var := getElem?_pos c.image.root.worker.params i inside
  obtain ⟨_,cell,rep⟩ := here.parameter var
  obtain ⟨_,bits⟩ := rep _ ⟨.u64,x.toNat⟩ (Option.join_eq_some.mp present) rfl
  have type_ := Renderer.Floating.Group.declared var slot
  rw [ty] at type_
  have word : c.image.root.worker.params[i].ty = .u64 := (Option.some.inj type_).symm
  rw [bits,word] at cell
  simp [Renderer.Floating.Flow.physical] at cell
  have fits : Vive.C.Scalar.CType.u64.Fits (x.toNat : Int) := (Datum.word x).fits
  simp [TupleAdapter.read,cell,Renderer.convert_id fits,guard]

theorem collected (h : ReturnedAt c.image true s work) :
    let xs := visible c.image.proc.decl s
    Complete c.header.inputs c.header.width xs ∧
      c.header.adapter.fields work = some (values c.header.inputs c.header.width xs) := by
  let xs := visible c.image.proc.decl s
  have one (i : Nat) (hi : i < c.header.width) :
      xs[c.header.inputs+i]? = some (some (.word (word xs (c.header.inputs+i)))) ∧
        TupleAdapter.read work (c.header.inputs+i) = some ((word xs (c.header.inputs+i)).toNat : Int) := by
    obtain ⟨x,hit,read⟩ := field c h _ (by omega : c.header.inputs ≤ c.header.inputs+i) (by rw [c.frame.1]; omega)
    have val : word xs (c.header.inputs+i) = x := by rw [word,hit]; rfl
    exact ⟨by rw [val]; exact hit,by rw [val]; exact read⟩
  refine ⟨fun i hi => (one i hi).1,?_⟩
  have f := ABI.Tuple.read_fields c.header.adapter (fun i => (word xs (c.header.inputs+i)).toNat) (work := work) (by
    simp only [c.header.shape.outputs,ABI.Tuple.Shape.arity c.header.shape]
    exact fun i hi => (one i hi).2)
  simpa only [c.header.shape.outputs,values] using f

def publish (a : TupleHeader prod) (dst : Destinations) (caller : Store) (ok : Bool) (slots : Slots) :=
  if ok then TupleAdapter.publish a.byValue dst caller (values a.inputs a.width slots)
  else declined a.byValue a.width caller

theorem finished (h : ReturnedAt c.image ok s work) :
    c.header.adapter.finish dst caller (.returned ok work) = publish c.header dst caller ok (visible c.image.proc.decl s) := by
  cases ok with
  | false => exact ABI.Tuple.Shape.refused c.header.shape
  | true =>
    rw [TupleAdapter.finish,(collected c h).2]
    simp [publish,TupleAdapter.success,c.header.shape.resultStyle]

end ViveProofs.Exports.Floating.Tuple
