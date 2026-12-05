-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Transfers.Retention
import Vive.Core.Native.Transfers.Local
import Vive.Core.Native.Transfers.Unwind
import Vive.Core.Native.Prepare
import Vive.Core.Native.WorkerSelection
import Vive.Core.Requirements.Closure
import Vive.Core.Reference.ParallelReturn
import Vive.Core.Reference.Typing.Control

/-! Inspect the actual input plan of a native translation unit, including
    custom plans. Rendering and native machine code remain separate. -/
namespace Vive.Core.Native
namespace Transfers
open Reference

/-- Both ordinary continuations agree with the reference call for every
    reply satisfying the worker's published contract. -/
theorem reply_target (reply : Typed.PromisedExit d values ok returned) (yes no : Nat) :
    (if ok then yes else refusalTarget d yes no) = (if ok then yes else no) := by
  by_cases h : d.fixedExit #[]
  · have accepted := reply (Bool.and_eq_true_iff.mp h).2
    simp [accepted]
  · simp [refusalTarget, h]

abbrev Positions (e : Emitter) (callee : CheckedProc) (xs : List Nat) (ws : List CallWindow) :=
  xs.length = callee.decl.args.length ∧ (ws.map (·.position)).Nodup ∧
  (∀ w ∈ ws, w.position < xs.length) ∧
  ∀ a ∈ xs.zip callee.decl.args, (e.slots[a.1]?).any fun s => a.2.ty.acceptsCallArg s.ty

abbrev Readable (q : CheckedProc) (plan : List Argument) :=
  ∀ pair ∈ plan.zipIdx, pair.1.writes = false → (q.decl.args[pair.2]?).any (·.live)

private def inspectSite (e : Emitter) : Instr → Result (List Formal)
  | .step (.call n _ xs ws) .. => do
    let callee ← lookupProc e.graph n
    let plan ← arguments e.typeAt e.callViews (e.inputs[n]?.getD []) callee.decl.args xs ws
    if Positions e callee xs ws ∧ Readable callee plan then
      return (demands xs plan).map (n,·)
    else throw s!"{e.proc.decl.name}: invalid argument positions for '{n}'"
  | _ => .ok []

private def inspectFrame (e : Emitter) : Result (List Formal) := do
  return (← e.proc.code.toList.mapM (inspectSite e)).flatten

private def inspectWorkers (l : Lowering) : Result (List Formal) := do
  return (← l.workerFrames.mapM fun w => inspectFrame (l.emitter w)).flatten

structure Certificate (l : Lowering) where
  seeds : List Formal
  workers : inspectWorkers l = .ok seeds
  retention : Retention l.graph seeds

def inspect (l : Lowering) : Result (Certificate l) :=
  match workers : inspectWorkers l with
  | .error e => .error e
  | .ok seeds =>
    match checked : Analysis.Reachable.reachableFromRoots seeds (children l.graph) with
    | .error e => .error e
    | .ok claims => .ok ⟨seeds,workers,⟨claims,checked⟩⟩

structure Prepared (p : Checked) (root : String) where
  lowering : Lowering
  prepared : Lowering.prepare p root "" false = .ok lowering
  transfers : Certificate lowering

def certify (p : Checked) (root : String) : Result (Prepared p root) :=
  match prepared : Lowering.prepare p root "" false with
  | .error e => .error e
  | .ok l => (inspect l).map fun c => ⟨l,prepared,c⟩

structure Call (c : Certificate l) (e : Emitter) (name : String)
    (xs : List Nat) (ws : List CallWindow) (callee : CheckedProc) (plan : List Argument) : Prop where
  graph : e.graph = l.graph
  inputs : e.inputs = l.inputs
  resolved : l.graph.findProc? name = some callee
  places : Positions e callee xs ws
  readable : Readable callee plan
  lowering : arguments e.typeAt e.callViews (e.inputs[name]?.getD []) callee.decl.args xs ws = .ok plan
  demands : ∀ j ∈ Transfers.demands xs plan, (name,j) ∈ c.retention.claims

private theorem resolved (got : lookupProc p n = .ok q) : p.findProc? n = some q := by
  simp only [lookupProc] at got
  split at got
  · cases got; rwa [Checked.findProc?_eq]
  · contradiction

theorem Certificate.call (c : Certificate l) (frame : f ∈ l.workerFrames) {pc : Nat}
    (site : f.proc.code[pc]? = some (.step (.call name ts xs ws) y z)) :
    ∃ q plan, Call c (l.emitter f) name xs ws q plan := by
  obtain ⟨rows,gather,all⟩ := Result.bind_ok c.workers
  obtain ⟨worker,present,frameOk⟩ := Requirements.mapM_member gather frame
  obtain ⟨parts,walk,joined⟩ := Result.bind_ok frameOk
  obtain ⟨needs,inside,callOk⟩ := Requirements.mapM_member walk
    (Array.mem_toList.mpr (Array.mem_of_getElem? site))
  obtain ⟨q,target,check⟩ := Result.bind_ok callOk
  obtain ⟨plan,lowered,required⟩ := Result.bind_ok check
  split at required
  · rename_i layout
    refine ⟨q,plan,rfl,rfl,resolved target,layout.1,layout.2,lowered,?_⟩
    intro j member
    apply c.retention.seed
    rw [←Except.ok.inj all]
    apply List.mem_flatten.mpr
    refine ⟨worker,present,?_⟩
    rw [←Except.ok.inj joined]
    apply List.mem_flatten.mpr
    refine ⟨needs,inside,?_⟩
    rw [←Except.ok.inj required]
    exact List.mem_map.mpr ⟨j,member,rfl⟩
  · contradiction

namespace Call
variable {c : Certificate l} (site : Call c e name xs ws q plan)

include site

theorem rendered : e.callActuals name q.decl.args xs ws = .ok (renderArguments e plan) := by
  rw [Emitter.callActuals,site.lowering]; rfl

theorem lookup : lookupProc e.graph name = .ok q := by
  have found := site.resolved
  rw [Checked.findProc?_eq] at found
  simp [lookupProc,site.graph,found,pure,Except.pure]

theorem emitted : Instructions.emitOp e cleanups pc (.call name ts xs ws) y z mode gate narrow =
    e.invoke cleanups pc y z q name xs ws (renderArguments e plan) := by
  change (do
    let q ← lookupProc e.graph name
    e.invoke cleanups pc y z q name xs ws (← e.callActuals name q.decl.args xs ws)) = _
  simp only [site.lookup,site.rendered,bind,Except.bind]

theorem shape : Layout xs ws plan := (layout site.lowering site.places.1).1

theorem argument {j : Nat} (operand : plan[j]? = some a) :
    xs[j]? = some a.slot ∧ (q.decl.args[j]?).map (fun s => s.ty) = some a.ty ∧
    a.byValue = (e.inputs[name]?.getD []).contains j ∧ (e.slots[a.slot]?).any (fun s => a.ty.acceptsCallArg s.ty) := by
  obtain ⟨places,types⟩ := layout site.lowering site.places.1
  obtain ⟨slot,_⟩ := places.place _ _ operand
  obtain ⟨ty,value⟩ := types _ _ operand
  refine ⟨slot,ty,value,?_⟩
  cases pos : q.decl.args[j]? <;> simp [pos] at ty
  rename_i formal
  rw [←ty]
  have paired : (xs.zip q.decl.args)[j]? = some (a.slot,formal) := by
    simp [List.zip,List.getElem?_zipWith,slot,pos]
  exact site.places.2.2.2 _ (List.mem_of_getElem? paired)

theorem entered (ready : ∀ w ∈ ws, WindowInputs s xs w) :
    Guards s plan ↔ ∃ parents, prepareCall s xs ws = .ok (some (enter s plan,parents)) :=
  site.shape.enter site.places.2.1 ready

theorem refused (ready : ∀ w ∈ ws, WindowInputs f.slots xs w)
    (at_ : f.proc.code[f.pc]? = some (.step (.call name ts xs ws) y z)) (fail : ¬Guards f.slots plan) :
    Machine.advance l.graph policy f stack m = .ok (.next {f with pc := z} stack m) ∧
    ∀ next host, Provider.Step l.graph policy oracle f stack m state next host →
      next = .next {f with pc := z} stack m ∧ host = state := by
  have bad := (site.shape.reject site.places.2.1 ready).mp fail
  exact ⟨by simp [Machine.advance,at_,bad,bind,Except.bind,pure,Except.pure],
    fun _ _ step => step.preflight at_ bad⟩

theorem pushed (ready : ∀ w ∈ ws, WindowInputs f.slots xs w)
    (at_ : f.proc.code[f.pc]? = some (.step (.call name ts xs ws) y z))
    (local_ : q.decl.nativeLeaf = none) (admit : Guards f.slots plan) :
    ∃ parents, prepareCall f.slots xs ws = .ok (some (enter f.slots plan,parents)) ∧
      Machine.advance l.graph policy f stack m = .ok (.next (Machine.frame q (enter f.slots plan))
        (⟨{f with slots := moveArgs f.slots xs},xs,parents,y,z⟩ :: stack) m) := by
  obtain ⟨parents,entered⟩ := (site.entered ready).mp admit
  refine ⟨_,entered,?_⟩
  simp only [Machine.advance,at_,entered,bind,Except.bind,Machine.findProc,site.resolved,local_]
  rfl

private theorem positions (prepared : prepareCall s xs ws = .ok (some (actual,parents))) :
    ∀ j ∈ Transfers.demands xs plan, j < actual.size ∧ (name,j) ∈ c.retention.claims := by
  intro j h
  refine ⟨?_,site.demands _ h⟩
  obtain ⟨⟨a,k⟩,member,hit⟩ := List.mem_filterMap.mp h
  change (if Needs xs a k then some k else none) = some j at hit
  split at hit <;> cases hit
  rw [prepare_size prepared,←site.shape.size]
  exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp member)).1

theorem returned (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (callee : Provider.History l.graph policy c.retention.supply q (entrySlots q actual) pc slots) :
    leave s slots plan = restoreArgs (moveArgs s xs) xs (restoreParents parents slots) :=
  site.shape.leave prepared (c.retention.returned site.resolved (site.positions prepared) callee)

/-- The logical result is represented by storage behind the emitted
    addresses, even when consumed cells retain stale descriptor bits. -/
theorem published [DecidableEq α] {address : String → α} (live : Live e address cells s)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (callee : Provider.History l.graph policy c.retention.supply q (entrySlots q actual) pc slots)
    (apart : ∀ a ∈ plan, a.writes → Apart e address (leave s slots plan) a.slot) :
    Live e address (publish e address cells stale plan slots)
      (restoreArgs (moveArgs s xs) xs (restoreParents parents slots)) := by
  rw [←site.returned prepared callee]
  exact live.published apart

theorem popped {f : Machine.Frame} (prepared : prepareCall f.slots xs ws = .ok (some (actual,parents)))
    (callee : Provider.History l.graph policy c.retention.supply q (entrySlots q actual) pc slots)
    (exit_ : q.code[pc]? = some (.ret ok)) :
    Machine.advance l.graph policy ⟨q,pc,slots⟩ (⟨{f with slots := moveArgs f.slots xs},xs,parents,y,z⟩ :: stack) m =
      .ok (.next {f with slots := leave f.slots slots plan, pc := if ok then y else z} stack m) := by
  rw [site.returned prepared callee]
  simp [Machine.advance,exit_,pure,Except.pure]

theorem external (ready : ∀ w ∈ ws, WindowInputs f.slots xs w)
    (at_ : f.proc.code[f.pc]? = some (.step (.call name ts xs ws) y z))
    (admit : Guards f.slots plan) (native : q.decl.nativeLeaf = some leaf)
    (supply : Provider.Supplies l.graph oracle c.retention.supply)
    (response : oracle leaf (enter f.slots plan) m before out after) :
    Provider.Call l.graph oracle f stack m before
      (.next {f with slots := leave f.slots out.slots plan, pc := if out.ok then y else z} stack out.mem) after := by
  obtain ⟨parents,prepared⟩ := (site.entered ready).mp admit
  have resolve : Machine.findProc l.graph name = .ok q := by simp only [Machine.findProc,site.resolved]
  obtain ⟨size,retained⟩ := supply _ _ _ resolve native _ _ _ _ _ response
  have key : q.decl.name = name := by simpa using List.find?_some (Provider.resolved resolve)
  rw [site.shape.leave prepared ⟨size,fun j h => retained _ (key.symm ▸ site.demands j h)⟩]
  exact .dispatch at_ prepared resolve native response

end Call
private theorem original {l : Lowering} (selected : w ∈ (l.planWorkers readTable prepared).workers) :
    ∃ f ∈ l.workerFrames, w.proc = f.proc ∧ w.slots = (l.emitter f).slots ∧
      w.callViews = (l.emitter f).callViews ∧ w.inputs = l.inputs ∧
      w.graph = l.graph := by
  obtain ⟨chosen,present,rfl⟩ := List.mem_map.mp selected
  obtain ⟨frame,here,eq⟩ := Optimizer.Workers.select_member present
  have proc : chosen.proc = frame.proc := congrArg (fun q : Optimizer.Procedure => q.proc) eq
  exact ⟨frame,here,proc,congrArg (fun q : CheckedProc => q.decl.slots.toArray) proc,congrArg callViews proc,rfl,rfl⟩

private theorem Call.reuse {c : Certificate l} (site : Call c e n xs ws q plan)
    (slots : other.slots = e.slots) (views : other.callViews = e.callViews) (inputs : other.inputs = e.inputs) (graph : other.graph = l.graph) :
    Call c other n xs ws q plan := by
  have types : other.typeAt = e.typeAt := by funext i; simp only [Emitter.typeAt,slots]
  exact ⟨graph,inputs.trans site.inputs,site.resolved,by simpa only [Positions,slots] using site.places,site.readable,
    by simpa only [types,views,inputs] using site.lowering,site.demands⟩

/-- Variant selection changes how the worker reads its own formals.
    Outgoing calls still use the certified target's ABI. -/
theorem Certificate.selected (c : Certificate l) (selected : w ∈ (l.planWorkers readTable prepared).workers)
    {pc : Nat} (site : w.proc.code[pc]? = some (.step (.call n ts xs ws) y z))
    (variant : Optimizer.Workers.WorkerVariant) :
    ∃ q plan, Call c (variantFrame variant w.toEmitter) n xs ws q plan := by
  obtain ⟨f,used,proc,slots,views,inputs,graph⟩ := original selected
  obtain ⟨q,plan,checked⟩ := c.call used (proc ▸ site)
  exact ⟨q,plan,checked.reuse slots views inputs graph⟩

/-- Both workers of a checked fork consume the plans of the ordinary
    calls identified by the dispatch instruction. -/
theorem Certificate.joined (c : Certificate l) (selected : w ∈ (l.planWorkers readTable prepared).workers)
    (variant : Optimizer.Workers.WorkerVariant) (gate : Parallel.site w.proc pc = .ok fork)
    (arm : a = fork.left ∨ a = fork.right) :
    let e := variantFrame variant w.toEmitter
    ∃ q plan, Call c e a.name a.slots [] q plan ∧ e.joinActuals a = .ok (plan.map (·.render e true |>.1)) := by
  let e := variantFrame variant w.toEmitter
  obtain ⟨_,_,⟨_,left⟩,⟨_,right,_⟩⟩ := ParallelReturn.site_calls _ _ _ gate
  have checked : ∃ q plan, Call c e a.name a.slots [] q plan := by
    rcases arm with rfl|rfl
    · exact c.selected selected left variant
    · exact c.selected selected right variant
  obtain ⟨q,plan,cert⟩ := checked
  refine ⟨q,plan,cert,?_⟩
  change e.joinActuals a = _
  simp only [Emitter.joinActuals,cert.lookup,cert.lowering,bind,Except.bind,pure,Except.pure]
  rfl

private theorem frames_inputs (hit : f ∈ Optimizer.Workers.frames p procs inputs banked faulty finite) :
    f.valueInputs = inputs.getD f.proc.decl.name [] := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  rfl

def Consistent (l : Lowering) := ∀ f ∈ l.workerFrames, f.valueInputs = l.inputs.getD f.proc.decl.name []

theorem preparedInputs
    (h : Lowering.prepare p root stem observe fresh bytes host proposal policy options separate imports abi = .ok l) :
    Consistent l := by
  suffices ok : Result.Ensures Consistent (Lowering.prepare p root stem observe fresh bytes host proposal policy options separate imports abi) by
    unfold Result.Ensures at ok; exact ok l h
  unfold Lowering.prepare
  repeat' first
    | exact fun _ hit => frames_inputs hit
    | intro _
    | simp only [Result.ensures_bind,Result.ensures_pure]
    | split

private theorem Consistent.worker (consistent : Consistent l)
    (selected : w ∈ (l.planWorkers readTable prepared).workers) :
    w.valueInputs = l.inputs.getD w.proc.decl.name [] := by
  obtain ⟨_,chosen,rfl⟩ := List.mem_map.mp selected
  obtain ⟨_,base,rfl⟩ := List.mem_map.mp chosen
  obtain ⟨f,used,rfl⟩ := List.mem_map.mp base
  exact consistent f used

/-- Ordinary, full and finite workers agree with their callers about
    pointer versus value transport. The checked variant has a private ABI. -/
theorem Call.prototype {c : Certificate l} (site : Call c e n xs ws q plan)
    (consistent : Consistent l) (target : w ∈ (l.planWorkers readTable prepared).workers)
    (name : w.proc.decl.name = n) (ordinary : variant ≠ Optimizer.Workers.WorkerVariant.checked)
    {j : Nat} (item : plan[j]? = some a) :
    a.byValue = (variantFrame variant w.toEmitter).valueInputs.contains j := by
  have base : (variantFrame variant w.toEmitter).valueInputs = w.valueInputs := by
    cases variant <;> first | rfl | contradiction
  rw [base,consistent.worker target,name,Std.HashMap.getD_eq_getD_getElem?,←site.inputs]
  exact (site.argument item).2.2.1

end Transfers
end Vive.Core.Native
