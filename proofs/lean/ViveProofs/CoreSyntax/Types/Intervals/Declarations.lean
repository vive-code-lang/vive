-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend
import ViveProofs.CoreSyntax.Types.Intervals.Scope
import ViveProofs.CoreSyntax.Body.Position
import ViveProofs.CoreSyntax.Linked.Program
import ViveProofs.CoreSyntax.Resolved.ResultOrigins

/-! Every formal of the linked source declaration has representable intervals throughout its resolved type, including nested alias applications. -/
namespace ViveProofs.CoreSyntax.Types.Intervals
open Vive.Core Result
open Arithmetic (Representable)

open Vive.Frontend

def Formals (d : Proc) := ∀ slot ∈ d.args, Ranged slot.ty

private theorem argument (h : Templates s) (made : Vive.Frontend.Header.argument s.resolve ps loc signature x = .ok slot) :
    Ranged slot.ty := by
  obtain ⟨_,_,made⟩ := bind_ok made
  obtain ⟨_,type_,eq⟩ := bind_ok made
  cases eq
  obtain ⟨⟨_,_⟩,_,type_⟩ := bind_ok type_
  obtain ⟨_,read,eq⟩ := bind_ok type_
  cases eq
  exact resolve h read

theorem header (h : Templates s) (made : Vive.Frontend.Header.read s.resolve imports loc file name private_ signature = .ok d) :
    Formals d := by
  obtain ⟨_,_,made⟩ := bind_ok made
  obtain ⟨_,_,made⟩ := bind_ok made
  obtain ⟨_,args,made⟩ := bind_ok made
  repeat' obtain ⟨_,_,made⟩ := bind_ok made
  cases made
  intro slot mem
  obtain ⟨_,_,made⟩ := mapM_produced args mem
  exact argument h made

private theorem mapped (spec : MapSpec) (name origin loc v) : Formals (spec.declaration name origin loc v) := by
  unfold Formals MapSpec.declaration MapSpec.procedure
  have capture (c : MapCapture) : Ranged c.ty := by cases c <;> constructor
  cases ip : spec.inPlace <;> cases cap : spec.capture <;>
    simp [Id.run,ip,cap,Ranged.word,Ranged.mutbytes,Ranged.bytes,capture]

private theorem tabulated (read : WordTable.procedure name file loc private_ width rows sourceName = .ok d) : Formals d := by
  obtain ⟨_,_,read⟩ := bind_ok read
  split at read <;> try contradiction
  cases read
  simp [Formals,WordTable.worker,Ranged.word]

private theorem resolved_origins (sig : Vive.Source.Signature) (args : List Slot) (enabled : Bool)
    (h : ∀ s ∈ args, Ranged s.ty) :
    ∀ s ∈ (if enabled then Vive.Frontend.Header.resultOrigins sig args else args), Ranged s.ty := by
  split <;> try exact h
  obtain ⟨_,eq,_⟩ := CoreSyntax.Resolved.origin_map sig args
  rw [eq]
  intro s mem
  obtain ⟨before,member,rfl⟩ := List.mem_map.mp mem
  exact h before member

theorem procedure (h : Templates s) (read : Vive.Frontend.procedure s.resolve rs fs file imports raw = .ok d) : Formals d := by
  cases route : raw.worker <;> simp only [Vive.Frontend.procedure,route,bind_assoc,pure_bind] at read
  case map spec =>
    cases read
    exact mapped spec raw.name file raw.header.location raw.isPrivate
  case table w => exact tabulated read
  case code p =>
    obtain ⟨_,made,read⟩ := bind_ok read
    have args := resolved_origins p.frame _ true (header h (of_mapError made))
    have same := congrArg Proc.args (CoreSyntax.Body.finished read).header
    change d.args = _ at same
    unfold Formals; rw [same]; exact args
  case method sig =>
    obtain ⟨_,made,read⟩ := bind_ok read
    cases read
    have args := resolved_origins sig _ sig.openReceiver?.isSome (header h (of_mapError made))
    exact args
  case foreign b =>
    obtain ⟨_,made,read⟩ := bind_ok read
    let frame := Vive.Frontend.providerFrame s.resolve b.target b.procedure.frame
    repeat' obtain ⟨_,_,read⟩ := bind_ok read
    cases read
    have args := resolved_origins frame _ frame.openReceiver?.isSome (header h (of_mapError made))
    exact args

theorem fromFiles (read : Vive.Frontend.fromFiles files = .ok source) (hit : d ∈ source.program.procs) : Formals d := by
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨_,_,plan⟩ := CoreSyntax.Linked.parseLinked_iff.mp read
  obtain ⟨m,_,input,_,decl,_,raw,_,built⟩ := plan.members.mp hit
  exact procedure (vocabulary plan.types) built

end ViveProofs.CoreSyntax.Types.Intervals

