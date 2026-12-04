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


private theorem accounted_of_agreement (cert : Certificate decls im.selected.target name hosted)
    (empty : Paired {} mem) (h : Agreement style dst caller s.arity s.width (target im xs policy mem fuel)
      (.returned flag fields after_,book)) : Accounted book := by
  cases h with
  | done pair_ _ reply =>
    cases reply with
    | returned eq _ _ | refused eq =>
      exact identities cert (Inventory.contains im.selected.body.cert.selected).1 im.selected.body.form.2.1 empty pair_ eq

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
