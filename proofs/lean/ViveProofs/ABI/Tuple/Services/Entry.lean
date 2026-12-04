-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.External.Tuple
import ViveProofs.Renderer.Shared.External.Execution
import ViveProofs.Renderer.Shared.Tuple
import ViveProofs.Renderer.Control.Provider
import ViveProofs.Renderer.Hosted.Replay

/-! The public entry resolves its named target in the active
    definition list. The direct pointer execution, renamed only
    at control labels, yields the same word return and host state. -/
namespace ViveProofs.ABI.Tuple.Services
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Service responses)
open Vive.C.Scalar.Control (normalized)
open Renderer.Control (logical)
variable {a : TupleAdapter} {w : Worker} {u : Vive.C.TranslationUnit} {svc : Service σ} {st end_ : σ}

abbrev Public (u : Vive.C.TranslationUnit) (svc : Service σ) := Shared.External.Tuple.call u.definitions svc
abbrev At (u : Vive.C.TranslationUnit) (sym : String) (w : Worker) (xs : List Int) :=
  Program.start u.definitions sym (w.storage xs)
abbrev Entered (a : TupleAdapter) (xs : List Int) (dst : Destinations) :=
  admitted (a.lookup xs) a.checks = some true ∧ a.ranges.all (·.passes dst)

private theorem entered (h : a.Calls w) (pass : Entered a xs dst) :
    let result := Foreign.run ds svc n (.running w ⟨w.entry,w.storage xs⟩ [],st) (Worker.physical ds)
    Shared.External.Tuple.invoke ds a w svc xs dst caller n st = (a.finish dst caller result.1.view,result.2) := by
  simp only [Shared.External.Tuple.invoke,TupleAdapter.start,if_pos h,pass.1,if_pos pass.2]
  obtain ⟨held,host⟩ := Renderer.Shared.External.runs (texts := ds) (read := Worker.physical ds) (st := st)
    (Renderer.Shared.activated (Renderer.Shared.storage w xs)) svc n
  refine Prod.ext ?_ host
  exact (Renderer.Shared.Tuple.published h _).trans (congrArg (a.finish dst caller) held.status)

variable (wrapper : u.definitions.getLast? = some text) (read : Parser.Tuple.parse text = some a)
    (found : Worker.resolve u.definitions a.target = some w) (calls : a.Calls w) (pass : Entered a xs dst)
include wrapper read found calls pass

theorem invocation (fuel : Nat) : ∃ state : Program.State × σ,
    Public u svc xs dst caller fuel st = (a.finish dst caller state.1.view,state.2) ∧
    Foreign.run u.definitions svc fuel (At u a.target w xs,st) = state.map logical id := by
  have norm := found
  rw [Renderer.Control.resolved] at norm
  obtain ⟨p,site,rfl⟩ := Option.map_eq_some'.mp norm
  have hr : a.Calls p := by simpa [TupleAdapter.Calls] using calls
  let s : Program.State := .running p ⟨p.entry,p.storage xs⟩ []
  refine ⟨Foreign.run u.definitions svc fuel (s,st) (Worker.physical u.definitions),?_,?_⟩
  · simp only [Public,Shared.External.Tuple.call,wrapper,Option.bind,read,site]
    exact entered hr pass
  · simp only [At,Program.start,found,Renderer.Control.cells,Renderer.Control.entrance]
    exact Renderer.Control.service _ svc (s,st) fuel

theorem finishes : (∃ n, Public u svc xs dst caller n st = (.returned ok fields store,end_)) ↔
    ∃ b s, Foreign.Execution u.definitions (responses svc) (At u a.target w xs) st b s end_ ∧
      a.finish dst caller (.returned b s) = .returned ok fields store := by
  constructor
  · rintro ⟨n,public_⟩
    obtain ⟨⟨state,last⟩,status,core⟩ := invocation (svc := svc) (st := st) (caller := caller) wrapper read found calls pass n
    obtain ⟨pub_,rfl⟩ := Prod.mk.inj (status.symm.trans public_)
    cases state with
    | running | undefined => cases pub_
    | returned b s => exact ⟨b,s,Renderer.Hosted.run_of_replay core,pub_⟩
  · rintro ⟨b,s,run_,done⟩
    obtain ⟨n,program⟩ := Renderer.Hosted.replay_of_run run_
    obtain ⟨⟨state,last⟩,status,core⟩ := invocation (svc := svc) (st := st) (caller := caller) wrapper read found calls pass n
    have same : (logical state,last) = (.returned b s,end_) := core.symm.trans program
    obtain ⟨eq,rfl⟩ := Prod.mk.inj same
    cases (Renderer.Control.returned _).mp eq
    exact ⟨n,status.trans (Prod.ext done rfl)⟩

end ViveProofs.ABI.Tuple.Services
