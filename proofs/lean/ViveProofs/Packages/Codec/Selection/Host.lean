-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Selection.Roots
import ViveProofs.Packages.Codec.Provider
import Vive.Compiler.Package.Reference
import Vive.Core.Reference.WordEntry

namespace ViveProofs.Packages.Codec.Select
open Vive.Core
open KeyLower

open Reference
open Vive.Compiler.Package (runReference invokeReference referenceProgram)
open Vive.Compiler.Opt (ProbeABI)

theorem entry (p : Checked) (n : String) : (graph p).entry n = (p.entry n).map worker := by
  unfold Checked.entry; rw [declarations]; cases p.findProc? n <;> rfl

theorem host (tokens : Headers p) (n : String) : prepareHostEntry (graph p) n = prepareHostEntry p n := by
  simp only [prepareHostEntry,lower tokens]

theorem observed (tokens : Headers p) (n : String) :
    runHostObserved (graph p) n inputs fuel policy = runHostObserved p n inputs fuel policy := by
  simp only [runHostObserved,host tokens]

theorem words (tokens : Headers p) (n : String) :
    runWordsObserved (graph p) n inputs fuel policy = runWordsObserved p n inputs fuel policy := by
  simp only [runWordsObserved,Execution.lookup,then_map,observed tokens]
  rfl

theorem run_entry (tokens : Headers p) (flags : List String) : runEntry (graph p) flags = runEntry p flags := by
  simp only [runEntry,entry,then_map,observed tokens]
  rfl

theorem abi (p : Checked) (input : Vive.Compiler.Opt.Request) : ProbeABI.prepare (graph p) input = ProbeABI.prepare p input := by
  simp only [ProbeABI.prepare,entry,then_map]
  rfl

theorem run_ref (tokens : Headers p) (n : String) :
    runReference (graph p) n inputs ranges fuel = runReference p n inputs ranges fuel := by
  simp only [runReference,abi,ProbeABI.reference,ProbeABI.observeReference,observed tokens]

private theorem first_missing (us : List Image) :
    (((us.map image).flatMap (·.members)).find? (·.body.isNone)) = ((us.flatMap (·.members)).find? (·.body.isNone)).map member := by
  simp [List.flatMap_map,image,←List.map_flatMap,List.find?_map,Function.comp_def,member]

theorem reference (us : List Image) : referenceProgram (us.map image) = (referenceProgram us).map graph := by
  simp only [referenceProgram,first_missing,link_image]
  cases (us.flatMap (·.members)).find? (·.body.isNone) <;> rfl

theorem invoke (ready : ∀ p, referenceProgram us = .ok p → Headers p) (root : String) :
    (reopen us >>= fun units => invokeReference units root inputs ranges fuel) = invokeReference us root inputs ranges fuel := by
  rw [reopen_image]
  change invokeReference (us.map image) root inputs ranges fuel = invokeReference us root inputs ranges fuel
  unfold invokeReference
  rw [reference,then_map]
  apply Replay.bind_same
  intro p h
  exact run_ref (ready p h) root

end ViveProofs.Packages.Codec.Select
