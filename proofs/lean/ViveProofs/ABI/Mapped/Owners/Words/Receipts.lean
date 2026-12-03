-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Words.Linked
import ViveProofs.ABI.Mapped.Owners.Receipts

/-! Relate the closed allocation ledger to the identity permutation
proved by the selected worker's occupancy certificate. -/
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

open FrameOccupancy.Composition (Certificate)
open Ownership (Asset)
open Vive.Compiler.ValueABI (WordFrame)
open ViveProofs.Execution (NonOwning)
open Vive.C.Scalar (Helpers)
variable {s : Schema} {graph : Checked} {name : String} {style : Bool} {output : Result Vive.C.Export}
variable (im : Image s graph name style output)
variable {xs : List UInt64} {dst : Destinations} {caller : Store} {policy : RunPolicy}
variable {alloc : Allocator} {mem : Memory} {fuel : Nat}


private theorem nonOwning (shape : WordFrame d n k) : NonOwning records d := by
  apply List.all_eq_true.mpr
  intro v mem
  obtain ⟨i,lt,eq⟩ := List.getElem_of_mem mem
  have ty := (shape.2 (v,i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [lt,eq]))).1
  have word : v.ty = .word := by split at ty <;> first | assumption | contradiction
  rw [word]
  rfl

private theorem capacity (s : Schema) (xs : List UInt64) : Asset.capacity.frame (arguments s xs) = 0 := by
  apply weight.zero
  intro v mem
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
  simp only [Array.getElem_toList,arguments,Schema.args,entryArgs,Array.getElem_ofFn]
  split <;> simp [Asset.slot]

private theorem balance_of_run (cert : Certificate decls im.selected.target name hosted)
    (empty : Paired {} mem) (pair_ : Paired book final)
    (run_ : target im xs policy mem fuel = .ok (stop,final)) : Accounted book := by
  have found := (Inventory.contains im.selected.body.cert.selected).1
  have shape := im.selected.body.form.2.1
  have can := Tuple.word_inputs (records := im.selected.target.records) shape (Vive.Compiler.ValueABI.words xs)
  have size : Asset.capacity.frame (arguments s xs) ≤ mem.held := by rw [capacity]; omega
  have exit := ViveProofs.Execution.serial cert found can size run_
  obtain ⟨releases,_,held⟩ := exit.releases can (nonOwning shape)
  have zero : mem.owners = 0 := empty.owners.symm
  have nil : mem.released = #[] := empty.released.symm
  refine ⟨?_,pair_.held.trans (held.trans empty.held.symm)⟩
  simpa [ViveProofs.Execution.newReleases,zero,nil,←pair_.owners,←pair_.released,List.range_eq_range'] using releases

private theorem accounted_of_agreement (cert : Certificate decls im.selected.target name hosted)
    (empty : Paired {} mem) (h : Agreement style dst caller s.arity s.width (target im xs policy mem fuel)
      (.returned flag fields after_,book)) : Accounted book := by
  cases h with
  | done pair_ _ reply =>
    cases reply with
    | returned eq _ _ | refused eq => exact balance_of_run im cert empty pair_ eq

theorem released_once (cert : Certificate decls im.selected.target name hosted)
    (rt : Runtime profile bits observe header) (hints : Helpers)
    (ok : Tuple.DestinationsOK (wrapper im) dst) (objects : Tuple.Objects (wrapper im) dst caller)
    (empty : Paired {} mem) (size : xs.length = s.arity) (sync : Synchronized im policy alloc xs fuel)
    (sent : run output profile bits observe header hints xs dst caller alloc fuel =
      some (.returned flag fields after_,book)) : Accounted book := by
  obtain ⟨out,ran,h⟩ := correspondence im ok objects empty size sync
  rw [linked im rt hints,ran] at sent
  rw [Option.some.inj sent] at h
  exact accounted_of_agreement im cert empty h

end ViveProofs.ABI.Mapped.Owners.Words
