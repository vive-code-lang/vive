-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Staged
import ViveProofs.ABI.Aggregates.Public

namespace ViveProofs.ABI.Aggregates.Publication
open Vive.Core Native.MappedC Native.MappedC.Bodies Native.ScalarC.Hosted Reference
open Vive.C.Mapped.Body.Public
open Vive.C.Scalar.Foreign (Service responses)
open Vive.Compiler.Rendered.Aggregates (Certificate)
open ABI.Mapped.Bodies (Rep)
open Renderer.Optimization (Observation)

variable {src low : Checked} {u : Vive.C.TranslationUnit} {svc : Service σ} (w : Certificate src low root sym u ds)
  {stage : Stage} {index : Nat} {result : Logical}

/-- Refusal leaves the caller's cell untouched. On success its payload
represents the last observed source slot, including the active arm. -/
def Receipt (stage : Stage) (index : Nat) (result : Logical) (m : Memory) (old : Option Cell) (out : Status) : Observation → Prop
  | none => False
  | some (false,_) => out = .returned false old
  | some (true,slots) => ∃ data, out = .returned true (some (stage.cell data)) ∧
    Rep (unitInventory w.target u).schema Public.space m result (some data) slots[index]?.join

variable (arity : w.image.root.proc.decl.args.length = index+1) (live : (index,result) ∈ results w.image.root.proc true)
include arity live

theorem published (shown : Providers.Represents w Public.space m obs b cells) :
    ∃ cell, stage.finish index old (.returned b cells) = .returned b cell ∧
      Receipt w stage index result m old (.returned b cell) obs := by
  obtain ⟨slots,rfl,held⟩ := shown
  cases b
  · exact ⟨old,rfl,rfl⟩
  have rep := held live
  obtain ⟨x,_,hit,got⟩ := rep.present
  refine ⟨some (stage.cell x),by simp [Stage.finish,hit],x,rfl,?_⟩
  have ⟨_,found,_⟩ := Option.bind_eq_some.mp got
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  rw [hit] at rep
  simpa [arity,inside,List.getElem_range,getElem!_pos slots index inside] using rep

variable (input : Providers.Inputs w xs) (init : Providers.Initial w.image Public.space m cells xs)
  (sup : Supplies (catalog src) (responses svc))
include input init sup

theorem forward (src_ : Renderer.Hosted.Original src root policy (responses svc) xs m st obs endMem last) :
    endMem = m ∧ ∃ k b cell, stage.invoke index u svc sym cells old st k = (.returned b cell,last) ∧
      Receipt w stage index result m old (.returned b cell) obs := by
  obtain ⟨same,b,dest,tr,rep⟩ := Providers.source_to_c w input init sup src_
  obtain ⟨k,hit⟩ := Renderer.Hosted.drive_of_trace tr
  change Vive.C.Mapped.Body.Providers.invoke u Public.space svc sym cells st k = (.returned b dest,last) at hit
  obtain ⟨cell,send,seen⟩ := published (old := old) (stage := stage) w arity live rep
  exact ⟨same,k,b,cell,by unfold Stage.invoke; rw [hit]; exact congrArg (·,last) send,seen⟩

theorem backward (hit : stage.invoke index u svc sym cells old st k = (.returned b cell,last)) :
    ∃ obs, Renderer.Hosted.Original src root policy (responses svc) xs m st obs m last ∧
      Receipt w stage index result m old (.returned b cell) obs := by
  unfold Stage.invoke at hit
  generalize done : Vive.C.Mapped.Body.Providers.invoke u Public.space svc sym cells st k = z at hit
  obtain ⟨state,final⟩ := z
  obtain ⟨published_,rfl⟩ := Prod.mk.inj hit
  cases state with
  | undefined | trapped | running => cases published_
  | returned flag dest =>
    obtain ⟨obs,src_,rep⟩ := Providers.c_to_source w input init sup (Renderer.Hosted.trace_of_drive done) policy
    obtain ⟨_,sent,r⟩ := published (old := old) (stage := stage) w arity live rep
    exact ⟨obs,src_,(sent.symm.trans published_) ▸ r⟩

theorem defined : (stage.invoke index u svc sym cells old st k).1 ≠ .undefined := by
  unfold Stage.invoke
  cases done : Vive.C.Mapped.Body.Providers.invoke u Public.space svc sym cells st k with
  | mk state final =>
    cases state with
    | running => intro h; cases h
    | trapped => exact (Providers.no_trap w init sup (Renderer.Hosted.trace_of_drive done) rfl).elim
    | undefined => exact (Providers.safe w init sup (Renderer.Hosted.trace_of_drive done) rfl).elim
    | returned b dest =>
      obtain ⟨_,_,rep⟩ := Providers.c_to_source w input init sup (Renderer.Hosted.trace_of_drive done) {}
      obtain ⟨_,sent,_⟩ := published (old := old) (stage := stage) w arity live rep
      simp [sent]

end ViveProofs.ABI.Aggregates.Publication
