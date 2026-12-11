-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Variants.Typed
import Vive.Core.Reference.FrameOccupancy.Arena.Visits
import Vive.Core.Native.BoundsProof
import Vive.Core.Native.Instructions

/-! A native worker consumes the actual tag solution of its optimizer
    run. The reference tag selects the same branch at every live PC. -/
namespace ViveProofs.Renderer.Variants
open Vive Vive.Core Reference Native FrameOccupancy.Composition

theorem plan {pc : Nat} {take : Bool} {l : Lowering} {w : WorkerPlan}
    (ran : Lowering.prepare graph root names observe fresh boundary layouts args policy opts separate imports abi = .ok l)
    (selected : w ∈ (l.planWorkers reader_ kernels).workers)
    (fixed : w.caseDecisions[pc]?.join = some take) :
    (Optimizer.Variants.decisions l.graph.records w.proc)[pc]?.join = some take := by
  obtain ⟨pr,opt,same,_,members⟩ := Bounds.prepared_workers ran
  obtain ⟨worker,chosen,rfl⟩ := List.mem_map.mp selected
  obtain ⟨frame,member,eq⟩ := Optimizer.Workers.select_member chosen
  have h := Optimizer.run_variants opt (members frame member)
  change worker.toProcedure.caseDecisions[pc]?.join = some take at fixed
  change (Optimizer.Variants.decisions l.graph.records worker.toProcedure.proc)[pc]?.join = some take
  rw [eq,h] at fixed
  split at fixed <;> try simp at fixed
  rwa [eq,same]

theorem outcome {l : Lowering} {w : WorkerPlan}
    (ran : Lowering.prepare graph root names observe fresh boundary layouts args policy opts separate imports abi = .ok l)
    (selected : w ∈ (l.planWorkers reader_ kernels).workers)
    (fixed : w.caseDecisions[pc]?.join = some take)
    (site : w.proc.code[pc]? = some (.step (.caseOf src tag fields borrowed) yes no))
    (cert : Certificate source l.graph root hosted) (resolved : l.graph.findProc? root = some first)
    (inputs : Inputs l.graph.records first.decl values)
    (current : Provider.Current l.graph runPolicy (Supply l.graph.records) first (entrySlots first values) ⟨w.proc,pc,s⟩ stack)
    (reference : runOp runPolicy s m (.caseOf src tag fields borrowed) = .ok out) : out.ok = take :=
  Optimizer.Variants.observed_case cert resolved inputs current (plan ran selected fixed) site reference

def branch (copies : String) (ok : Bool) (yes no : Nat) : C.Statement :=
  if ok then copies ++ " " ++ C.go yes else C.go no

theorem emitted {e : Emitter} {gate : Option (GuardedAccess e.proc e.elisions.descriptors)} {fp window : Bool}
    (test : e.caseDecisions[pc]?.join = some take)
    (rendered : Instructions.emitOp e plans pc (.caseOf src tag fields borrowed) yes no body gate fp window = .ok stmt) :
    ∃ copies, stmt = branch copies take yes no := by
  unfold Instructions.emitOp at rendered
  simp only [test] at rendered
  obtain ⟨_,_,next⟩ := Result.bind_ok rendered
  split at next <;> try contradiction
  split at next <;> try contradiction
  obtain ⟨_,_,next⟩ := Result.bind_ok next
  obtain ⟨rows,_,done⟩ := Result.bind_ok next
  refine ⟨String.intercalate " " rows,?_⟩
  cases take <;> exact (Except.ok.inj done).symm

theorem target {l : Lowering} {w : WorkerPlan}
    {gate : Option (GuardedAccess w.proc w.elisions.descriptors)} {fp window : Bool}
    (ran : Lowering.prepare graph root names observe fresh boundary layouts args policy opts separate imports abi = .ok l)
    (selected : w ∈ (l.planWorkers reader_ kernels).workers)
    (fixed : w.caseDecisions[pc]?.join = some take)
    (site : w.proc.code[pc]? = some (.step (.caseOf src tag fields borrowed) yes no))
    (cert : Certificate source l.graph root hosted) (resolved : l.graph.findProc? root = some first)
    (inputs : Inputs l.graph.records first.decl values)
    (current : Provider.Current l.graph runPolicy (Supply l.graph.records) first (entrySlots first values) ⟨w.proc,pc,s⟩ stack)
    (reference : runOp runPolicy s m (.caseOf src tag fields borrowed) = .ok out)
    (rendered : Instructions.emitOp (variantFrame variant w.toEmitter) plans pc (.caseOf src tag fields borrowed) yes no body gate fp window = .ok stmt) :
    ∃ copies, stmt = branch copies out.ok yes no := by
  rw [outcome ran selected fixed site cert resolved inputs current reference]
  exact emitted (e := variantFrame variant w.toEmitter) fixed rendered

theorem arena {l : Lowering} {w : WorkerPlan}
    {gate : Option (GuardedAccess w.proc w.elisions.descriptors)} {fp window : Bool}
    (ran : Lowering.prepare graph root names observe fresh boundary layouts args policy opts separate imports abi = .ok l)
    (selected : w ∈ (l.planWorkers reader_ kernels).workers)
    (fixed : w.caseDecisions[pc]?.join = some take)
    (site : w.proc.code[pc]? = some (.step (.caseOf src tag fields borrowed) yes no))
    (cert : Ownership.Arena.Certificate source l.graph root)
    (frame : Ownership.Arena.FrameOK cert args_ ⟨w.proc,pc,s⟩)
    (reference : runOp runPolicy s m (.caseOf src tag fields borrowed) = .ok out)
    (rendered : Instructions.emitOp (variantFrame variant w.toEmitter) plans pc (.caseOf src tag fields borrowed) yes no body gate fp window = .ok stmt) :
    ∃ copies, stmt = branch copies out.ok yes no := by
  obtain ⟨rows,_,here⟩ := frame
  rw [Optimizer.Variants.path_case here.path (plan ran selected fixed) site reference]
  exact emitted (e := variantFrame variant w.toEmitter) fixed rendered

open Interleaving.Hosted (focus)
private theorem focused {c : Ownership.Arena.Certificate src p root}
    (tree : Ownership.Arena.Forest c policy top args task) (at_ : focus route task = some a) :
    ∃ input, Ownership.Arena.FrameOK c input a.frame := by
  induction tree generalizing route with
  | active here =>
    cases route with
    | cons side rest => cases side <;> contradiction
    | nil =>
      cases at_
      obtain ⟨args,seen,_⟩ := here.now
      exact ⟨args,seen⟩
  | done input exit past =>
    cases route with
    | nil => contradiction
    | cons side rest => cases side <;> contradiction
  | joining _ _ _ _ _ _ il ir =>
    cases route with
    | nil => contradiction
    | cons side rest =>
      cases side
      · exact il at_
      · exact ir at_

theorem scheduled {l : Lowering} {w : WorkerPlan}
    {gate : Option (GuardedAccess w.proc w.elisions.descriptors)} {fp window : Bool}
    (ran : Lowering.prepare graph root names observe fresh boundary layouts args policy opts separate imports abi = .ok l)
    (selected : w ∈ (l.planWorkers reader_ kernels).workers)
    (fixed : w.caseDecisions[pc]?.join = some take)
    (site : w.proc.code[pc]? = some (.step (.caseOf src tag fields borrowed) yes no))
    (cert : Ownership.Arena.Certificate source l.graph root)
    (forest : Ownership.Arena.Forest cert runPolicy top input task)
    (here : focus route task = some activation)
    (address : activation.frame = ⟨w.proc,pc,s⟩)
    (reference : runOp runPolicy s m (.caseOf src tag fields borrowed) = .ok out)
    (rendered : Instructions.emitOp (variantFrame variant w.toEmitter) plans pc (.caseOf src tag fields borrowed) yes no body gate fp window = .ok stmt) :
    ∃ copies, stmt = branch copies out.ok yes no := by
  obtain ⟨_,h⟩ := focused forest here
  rw [address] at h
  exact arena ran selected fixed site cert h reference rendered

end ViveProofs.Renderer.Variants
