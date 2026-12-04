-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Words.Frame
import ViveProofs.ABI.Mapped.Owners.Groups.Execution
import ViveProofs.ABI.Mapped.Owners.Receipts
import ViveProofs.ABI.Tuple.Optimization

/-! A grouped worker returns the same ledger as the source. A
word-only public signature and its occupancy certificate establish
that every fresh owner has been released when control returns. -/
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
open Vive.Compiler.Rendered.Owners (Bundle)
open Vive.Compiler.ValueABI (WordFrame)
open ViveProofs.Execution (NonOwning)
variable {graph : Checked} {s : Schema} {xs : List UInt64} {space : Space} {mem : Memory} {u : Inventory}

private theorem nonOwning (shape : WordFrame d n k vacantOnRefusal) : NonOwning records d := by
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


theorem identities (cert : Certificate decls graph name hosted) (found : graph.findProc? name = some proc)
    (shape : WordFrame proc.decl s.arity s.width vacantOnRefusal) (empty : Paired {} mem) (pair_ : Paired book final)
    (run_ : exec graph policy fuel (Reference.Machine.frame proc (arguments s xs)) [] mem = .ok (stop,final)) :
    Accounted book := by
  have can := Tuple.word_inputs (records := graph.records) shape (Vive.Compiler.ValueABI.words xs)
  have size : Asset.capacity.frame (arguments s xs) ≤ mem.held := by rw [capacity]; omega
  have exit := ViveProofs.Execution.serial cert found can size run_
  obtain ⟨releases,_,held⟩ := exit.releases can (nonOwning shape)
  have zero : mem.owners = 0 := empty.owners.symm
  have nil : mem.released = #[] := empty.released.symm
  refine ⟨?_,pair_.held.trans (held.trans empty.held.symm)⟩
  simpa [ViveProofs.Execution.newReleases,zero,nil,←pair_.owners,←pair_.released,List.range_eq_range'] using releases


private theorem closed (all : Accounted l) : Closed l :=
  ⟨by simpa using all.1.length_eq.symm,all.2⟩

private theorem one (eq : w.proc = dest.proc) (one : Status u.schema w space mem src result) :
    Status u.schema dest space mem src result := by
  obtain ⟨state,book⟩ := result
  cases state <;> try assumption
  obtain ⟨s,m,run_,holds,region,pair_,paid⟩ := one
  exact ⟨s,m,run_,eq ▸ holds,region,pair_,paid⟩

private theorem joined (g : Native.MappedC.Owners.Groups.Group u k) (cert : Certificate decls u.graph k.1 hosted)
    (shape : WordFrame g.root.proc.decl s.arity s.width vacantOnRefusal) (empty : Paired {} mem)
    (group : Groups.Status g space mem (exec u.graph policy fuel (Reference.Machine.frame g.root.proc (arguments s xs)) [] mem) result) :
    Status u.schema g.root space mem (exec u.graph policy fuel (Reference.Machine.frame g.root.proc (arguments s xs)) [] mem) result := by
  obtain ⟨state,book⟩ := result
  cases state <;> try assumption
  obtain ⟨slots,m,ran,held,paid,regions⟩ := group
  have all := identities cert (Inventory.contains g.selected).1 shape empty paid ran
  exact ⟨slots,m,ran,held,regions,paid,closed all⟩

theorem bundle (b : Bundle u k) (shape : WordFrame b.root.proc.decl s.arity s.width vacantOnRefusal)
    (empty : Paired {} mem) (size : (arguments s xs).size = b.root.proc.decl.args.length)
    (entry : Holds u.schema space mem (inputs b.root.proc) cells (entrySlots b.root.proc (arguments s xs)))
    (sync : Compatible policy alloc space u.unit fuel (Body.start u.unit k.2 cells,{})) :
    Status u.schema b.root space mem (exec u.graph policy fuel (Reference.Machine.frame b.root.proc (arguments s xs)) [] mem)
      (Vive.C.Mapped.Owners.run .specified alloc .specified space u.unit fuel (Body.start u.unit k.2 cells,{})) := by
  cases b with
  | single c => exact one (u := u) (w := Native.MappedC.Owners.extend c.root c.table) rfl (agreement_unit c empty size entry sync)
  | group g cert =>
    have inputs := Tuple.word_inputs (records := u.graph.records) shape (Vive.Compiler.ValueABI.words xs)
    have enough : Asset.capacity.frame (arguments s xs) ≤ mem.held := by rw [capacity]; omega
    have funded := Groups.Funded.prefix_ (policy := policy) cert (Inventory.contains g.selected).1 inputs enough .begin
    exact joined g cert shape empty (Groups.agreement g funded empty size entry sync)

end ViveProofs.ABI.Mapped.Owners.Words
