-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Words.Execution
import ViveProofs.ABI.Tuple.Optimization

/-! Connect the selected original procedure to the checked C worker.
The optimizer relation uses independent instruction budgets and
preserves both the result words and final memory. -/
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

open Renderer.Optimization (Completed completed_certificate)
open Vive.Compiler.Optimization (observed)
open Vive.Compiler.Correspondence.Lexical (Packet)
variable {s : Schema} {graph : Checked} {name : String} {style : Bool} {output : Result Vive.C.Export}
variable (im : Image s graph name style output)
variable {xs : List UInt64} {dst : Destinations} {caller : Store} {policy : RunPolicy}
variable {alloc : Allocator} {mem : Memory} {fuel : Nat}


private theorem path_iff (path : Vive.Compiler.Rendered.Path g root g')
    (src : g.findProc? root = some src_) (dst : g'.findProc? root = some dst_)
    (args : FrameOccupancy.Composition.Inputs g.records src_.decl slots) :
    Completed g src_ policy slots mem pk final ↔ Completed g' dst_ policy slots mem pk final := by
  cases path with
  | direct => cases Option.some.inj (src.symm.trans dst); rfl
  | optimized cert => exact completed_certificate cert src dst args

theorem transfer :
    Completed graph im.proc policy (arguments s xs) mem pk final ↔
      Completed im.selected.target (context im).proc policy (arguments s xs) mem pk final := by
  exact path_iff im.selected.path im.found (Inventory.contains im.selected.body.cert.selected).1
    (Tuple.word_inputs im.frame (Vive.Compiler.ValueABI.words xs))

def Returns (xs : List UInt64) (policy : RunPolicy) (mem : Memory) (pk : Option Packet) (stats : Counts) :=
  ∃ n, Answered s.arity s.width (source im xs policy mem n) pk stats

def Delivers (xs : List UInt64) (dst : Destinations) (caller : Store) (alloc : Allocator)
    (pk : Option Packet) (stats : Counts) :=
  ∃ fuel out, Vive.C.Mapped.Owners.words im.product xs dst caller alloc fuel = some out ∧
    Reply style s.width dst caller out pk stats

private theorem same (h : Vive.Compiler.Optimization.observed im.proc.decl.args.length a =
    Vive.Compiler.Optimization.observed (context im).proc.decl.args.length b) :
    Vive.Compiler.Optimization.observed (s.arity+s.width) a = Vive.Compiler.Optimization.observed (s.arity+s.width) b := by
  have right : (context im).proc.decl.args.length = s.arity+s.width := im.selected.body.form.2.1.1
  rwa [im.frame.1,right] at h

variable (ok : Tuple.DestinationsOK (wrapper im) dst) (objects : Tuple.Objects (wrapper im) dst caller)
variable (empty : Paired {} mem) (size : xs.length = s.arity)
variable (sync : ∀ fuel, Synchronized im policy alloc xs fuel)
include ok objects empty size sync


theorem source_to_c (done : source im xs policy mem n = .ok (stop,final)) :
    ∃ k out, Vive.C.Mapped.Owners.words im.product xs dst caller alloc k = some out ∧
      Agreement style dst caller s.arity s.width (source im xs policy mem n) out := by
  obtain ⟨k,r,ran,eq⟩ := (transfer im).mp ⟨n,stop,done,rfl⟩
  obtain ⟨t,got,ag⟩ := correspondence im ok objects empty size (sync k)
  exact ⟨k,t,got,ag.rebase done ran (same im eq.symm)⟩

theorem c_to_source (ran : Vive.C.Mapped.Owners.words im.product xs dst caller alloc k = some actual)
    (reply : Reply style s.width dst caller actual pk stats) :
    ∃ n, Agreement style dst caller s.arity s.width (source im xs policy mem n) actual := by
  obtain ⟨t,got,ag⟩ := correspondence im ok objects empty size (sync k)
  cases Option.some.inj (got.symm.trans ran)
  obtain ⟨m,⟨bit,slots,recv,_⟩,_⟩ := ag.packet_iff.mpr reply
  obtain ⟨n,r,done,eq⟩ := (transfer im).mpr ⟨k,.returned bit slots,recv,rfl⟩
  exact ⟨n,ag.rebase done recv (same im eq)⟩

theorem answers_iff : Returns im xs policy mem pk stats ↔ Delivers im xs dst caller alloc pk stats := by
  constructor
  · rintro ⟨n,h⟩
    have result := h
    obtain ⟨_,⟨_,_,ran,_⟩,_⟩ := result
    obtain ⟨k,t,sent,ag⟩ := source_to_c im ok objects empty size sync ran
    exact ⟨k,t,sent,ag.packet_iff.mp h⟩
  · rintro ⟨k,t,ran,rep⟩
    obtain ⟨n,ag⟩ := c_to_source im ok objects empty size sync ran rep
    exact ⟨n,ag.packet_iff.mpr rep⟩

end ViveProofs.ABI.Mapped.Owners.Words
