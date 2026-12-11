-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.WorkersProof
import Vive.Core.Native.Bounds
import Vive.Core.Native.GuardedAccess
import Vive.Core.Native.WorkerSelection
import Vive.Core.Optimize.ElisionProof
import Vive.Core.Reference.Provider.Memory

namespace Vive.Core.Native.Bounds
open Reference Optimizer

private theorem module_graph (h : Module.lower pr entry layout inputs watch banks boundary = .ok m) :
    m.graph = pr.graph ∧ m.effects = pr.effects := by
  suffices ok : Result.Ensures (fun m : Module => m.graph = pr.graph ∧ m.effects = pr.effects)
      (Module.lower pr entry layout inputs watch banks boundary) by
    unfold Result.Ensures at ok; exact ok m h
  unfold Module.lower
  repeat' first
    | intro _
    | simp only [Result.ensures_bind,Result.ensures_pure]
    | split
    | trivial

structure Provenance (l : Lowering) (root : String) (ctx : EffectContext) : Prop where
  effects : l.effects = EffectPlan.build l.graph (InputPlan.analyze l.graph) ctx
  routed : ∀ w ∈ l.workerFrames, w.Routed l.graph
  issued : ∀ w ∈ l.workerFrames, w.elisions.Issued l.graph root (InputPlan.analyze l.graph)
    (EffectPlan.build l.graph (InputPlan.analyze l.graph) ctx)

/-- The bounds evidence is indexed by the output of the actual optimizer run. -/
theorem prepared_inventory (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l) :
    ∃ pr, Optimizer.run graph entry fresh policy opts (boundary.context imports abi) = .ok pr ∧
      l.graph = pr.graph ∧ Provenance l entry (boundary.context imports abi) ∧
      l.workerFrames.map (·.toProcedure) = pr.procedures := by
  unfold Lowering.prepare at ran
  cases hit : abi.cBinding? <;> rw [hit] at ran <;> obtain ⟨_,_,h⟩ := Result.bind_ok ran
  all_goals
    obtain ⟨pr,optimized,h⟩ := Result.bind_ok h
    split at h <;> obtain ⟨_,_,h⟩ := Result.bind_ok h
    all_goals
      dsimp only at h
      generalize HostView.ABI.cBinding? _ = binding at h
      cases binding <;> obtain ⟨_,_,h⟩ := Result.bind_ok h
      all_goals
        obtain ⟨m,built,done⟩ := Result.bind_ok h
        cases done
        have origin := module_graph built
        have same : (opts.debugInfo.elim m m.withDebug).graph = pr.graph := by
          cases opts.debugInfo <;> exact origin.1
        have effects : (opts.debugInfo.elim m m.withDebug).effects = pr.effects := by
          cases opts.debugInfo <;> exact origin.2
        refine ⟨pr, optimized, same, ?_,by simp [Workers.frames,List.map_map,Function.comp_def]⟩
        constructor
        · simpa only [same,effects] using run_effects optimized
        · intro w member
          simpa only [same] using Workers.frames_routed optimized member
        intro w member
        have here := run_issued optimized (Workers.frames_member member)
        simpa only [same] using here

/-- With the same call boundary and pass settings, individual inspection
    selects the optimizer procedure retained by native preparation. -/
theorem prepared_lookup (ran : Lowering.prepare graph entry names observe true boundary layout inputs policy opts separate imports abi = .ok l)
    (name : String) :
    runWorker? graph entry name policy opts (boundary.context imports abi) = .ok (l.worker? name) := by
  obtain ⟨pr,optimized,_,_,inventory⟩ := prepared_inventory ran
  simp only [runWorker?_eq, optimized, Except.map, ← inventory, List.find?_map, Function.comp_def, Lowering.worker?]

theorem prepared_workers (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l) :
    ∃ pr, Optimizer.run graph entry fresh policy opts (boundary.context imports abi) = .ok pr ∧
      l.graph = pr.graph ∧ Provenance l entry (boundary.context imports abi) ∧
      ∀ f ∈ l.workerFrames, f.toProcedure ∈ pr.procedures := by
  obtain ⟨pr,opt,same,proof,inventory⟩ := prepared_inventory ran
  refine ⟨pr,opt,same,proof,?_⟩
  intro f h
  rw [←inventory]
  exact List.mem_map.mpr ⟨f,h,rfl⟩

theorem prepared_program (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l) :
    ∃ pr, Optimizer.run graph entry fresh policy opts (boundary.context imports abi) = .ok pr ∧
      l.graph = pr.graph ∧ Provenance l entry (boundary.context imports abi) := by
  obtain ⟨pr,optimized,same,origin,_⟩ := prepared_workers ran
  exact ⟨pr,optimized,same,origin⟩

theorem prepared (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l) :
    Provenance l entry (boundary.context imports abi) := by
  obtain ⟨_, _, _, proof⟩ := prepared_program ran
  exact proof

theorem Provenance.selected (h : Provenance l root ctx)
    (selected : w ∈ (l.planWorkers reader_ kernels).workers) :
    w.elisions.Issued l.graph root (InputPlan.analyze l.graph)
      (EffectPlan.build l.graph (InputPlan.analyze l.graph) ctx) := by
  obtain ⟨chosen,member,rfl⟩ := List.mem_map.mp selected
  obtain ⟨frame,here,eq⟩ := Workers.select_member member
  change chosen.toProcedure.elisions.Issued _ _ _ _
  rw [eq]
  exact h.issued frame here

private theorem resolve_ordinary (chosen : (GuardedAccess.resolve q pc op body none).1 = .proved) :
    Elision.sameAddress q.proc pc op = true ∧ q.inBounds pc body = true := by
  unfold GuardedAccess.resolve at chosen
  cases addr : Elision.sameAddress q.proc pc op <;> cases fit : q.inBounds pc body <;>
    simp [addr,fit,AccessBounds.of] at *

/-- The origins and reference observations concern the chosen worker of
    the emitted graph. A normal or exceptional instruction result neither
    inherits an earlier graph's address nor changes the logical width. -/
theorem table_bound (issued : q.elisions.Issued prog entry inputs summaries)
    (returned : ReturnBounds.Issued prog summaries.returned inputs)
    (kept : ReturnBounds.InputEvidence prog inputs)
    (selected : (GuardedAccess.resolve q pc op body none).1 = .proved)
    (address : Access.ofOp op = some a)
    (rootLookup : prog.procs.find? (·.decl.name == entry) = some root)
    (reach : Reachable prog policy root args initial q.proc pc s)
    (gate : Elision.dispatched q.toWorker start body) (shape : start.size = q.proc.decl.slots.length)
    (path : History prog policy q.proc start pc s)
    (index : readArg s a.index = .ok v) (storage : Elision.Storage s a.owner a.kind n) :
    v.toNat + a.width ≤ n := by
  obtain ⟨e,claims,same,rfl,rfl,rfl,rfl⟩ := issued
  obtain ⟨match_,used⟩ := resolve_ordinary selected
  rw [Procedure.inBounds,same] at used
  exact Elision.reference_bound e used match_ address returned kept rootLookup reach gate shape path index storage

/-- This is the source-only native selection, including both checked and
    specialized dispatch. It assumes no bounds, summaries or optimizer
    certificates from the caller of the theorem. -/
theorem selected_bound
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (source : ReturnBounds.ClosedSource l.graph)
    (worker : w ∈ (l.planWorkers reader_ kernels).workers)
    (selected : (GuardedAccess.resolve w.toProcedure pc op body none).1 = .proved)
    (address : Access.ofOp op = some a)
    (rootLookup : l.graph.procs.find? (·.decl.name == entry) = some root)
    (reach : Reachable l.graph exec root args initial w.proc pc s)
    (gate : Elision.dispatched w.toWorker start body) (shape : start.size = w.proc.decl.slots.length)
    (path : History l.graph exec w.proc start pc s)
    (index : readArg s a.index = .ok v) (storage : Elision.Storage s a.owner a.kind n) :
    v.toNat + a.width ≤ n :=
  table_bound ((prepared ran).selected worker) (ReturnBounds.issued_source source)
    (ReturnBounds.source_inputs _ (fun q m => (source q m).2)) selected address rootLookup reach gate shape path index storage

theorem ordinary_bound
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (source : ReturnBounds.ClosedSource l.graph)
    (worker : w ∈ (l.planWorkers reader_ kernels).workers)
    (selected : (GuardedAccess.resolve w.toProcedure pc op .ordinary none).1 = .proved)
    (address : Access.ofOp op = some a)
    (rootLookup : l.graph.procs.find? (·.decl.name == entry) = some root)
    (arity : args.size = root.decl.args.length) (calls : incomingArity l.graph w.proc)
    (reach : Reachable l.graph exec root args initial w.proc pc s)
    (index : readArg s a.index = .ok v) (storage : Elision.Storage s a.owner a.kind n) :
    v.toNat + a.width ≤ n := by
  obtain ⟨start,path⟩ := reach.history
  have shape := reach.frame_size (List.mem_of_find?_eq_some rootLookup) arity calls
  rw [path.frame_size] at shape
  exact selected_bound ran source worker selected address rootLookup reach trivial shape path index storage


theorem retained_inputs (checked : InputPlan.retention prog inputs) : ReturnBounds.InputEvidence prog inputs := by
  have certified := InputPlan.retained_at checked (supplied := fun _ _ _ _ => False) (fun _ _ _ _ h => h.elim)
  constructor
  intro policy name i q start pc s member found path
  have named := List.find?_some found
  simp only [beq_iff_eq] at named
  exact certified.source (List.mem_of_find?_eq_some found) (.lift path) i (by rwa [named])

theorem linked_at (ok : linked l) (member : q ∈ l.graph.procs) :
    (l.procedureIds[q.decl.name]?.bind (l.graph.procs.toArray[·]?)) = some q ∧
      (0 < q.code.size → q.decl.nativeLeaf = none) ∧ q.code.all (callFits l.graph.procs.toArray l.procedureIds) := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
  have test := List.all_eq_true.mp ok (q,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at test
  refine ⟨by simp [test.1.1,hit],?_,test.2⟩
  intro size
  rcases Bool.or_eq_true_iff.mp test.1.2 with ordinary | empty
  · simpa using ordinary
  · simp [Array.isEmpty] at empty
    simp [empty] at size

theorem linked_name (ok : linked l) (member : q ∈ l.graph.procs) :
    l.graph.procs.find? (·.decl.name == q.decl.name) = some q := by
  have self := (linked_at ok member).1
  cases lookup : l.graph.procs.find? (·.decl.name == q.decl.name) with
  | none => simpa using List.find?_eq_none.mp lookup q member
  | some other =>
    have name := beq_iff_eq.mp (List.find?_some (p := fun r : CheckedProc => r.decl.name == q.decl.name) lookup)
    have them := (linked_at ok (List.mem_of_find?_eq_some lookup)).1
    rw [name,self] at them
    exact them.symm

theorem linked_arity (ok : linked l) (member : q ∈ l.graph.procs) : incomingArity l.graph q := by
  apply List.all_eq_true.mpr
  intro caller here
  apply Array.all_eq_true.mpr
  intro pc bound
  have hit := Array.all_eq_true.mp (linked_at ok here).2.2 pc bound
  unfold acceptsArity
  split <;> try rfl
  rename_i name _ args _ _ _ site
  by_cases same : name = q.decl.name
  · rw [site] at hit
    simp only [callFits,same,(linked_at ok member).1,Option.any_some,beq_iff_eq] at hit
    simp [hit]
  · simp [same]

theorem inspected_facts (passed : (inspect l).sourceTables = true) (ctx : EffectContext) :
    let inputs := InputPlan.analyze l.graph
    ReturnBounds.Issued l.graph (EffectPlan.build l.graph inputs ctx).returned inputs ∧
      ReturnBounds.InputEvidence l.graph inputs := by
  obtain ⟨⟨links,source⟩,inputs⟩ := (Bool.and_eq_true_iff.mp passed).imp_left Bool.and_eq_true_iff.mp
  have local_ := fun q h => And.intro (linked_name links (q := q) h)
    (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp source q h))
  refine ⟨ReturnBounds.issued_local local_,?_⟩
  rcases Bool.or_eq_true_iff.mp inputs with words | refs
  · exact ReturnBounds.source_inputs _ fun q h => ⟨(local_ q h).2,fun a active => by
      simpa using List.all_eq_true.mp (List.all_eq_true.mp words q h) a active⟩
  · exact retained_inputs refs


/-- A successful inspection discharges every static condition, including
    shared-reference preservation, concrete target lookup and call arity.
    Ordinary execution needs no gate. Guarded copies use the entry test
    of the body running this instruction. -/
theorem inspected_bound
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (passed : (inspect l).sourceTables = true)
    (worker : w ∈ (l.planWorkers reader_ kernels).workers)
    (selected : (GuardedAccess.resolve w.toProcedure pc op body none).1 = .proved)
    (address : Access.ofOp op = some a)
    (rootLookup : l.graph.procs.find? (·.decl.name == entry) = some root)
    (arity : args.size = root.decl.args.length)
    (reach : Reachable l.graph exec root args initial w.proc pc s)
    (hot : body ≠ .ordinary → ∃ start, History l.graph exec w.proc start pc s ∧ Elision.dispatched w.toWorker start body)
    (index : readArg s a.index = .ok v) (storage : Elision.Storage s a.owner a.kind n) :
    v.toNat + a.width ≤ n := by
  obtain ⟨returned,kept⟩ := inspected_facts passed (boundary.context imports abi)
  obtain ⟨init,_,saved,trace⟩ := reach.calls
  have rootHere := List.mem_of_find?_eq_some rootLookup
  have shape := reach.frame_size rootHere arity
    (linked_arity (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).1 (saved.inProgram rootHere))
  obtain ⟨start,path,gate⟩ : ∃ start, History l.graph exec w.proc start pc s ∧
      Elision.dispatched w.toWorker start body := by
    by_cases h : body = .ordinary
    · exact ⟨init,trace,by simp [h,Elision.dispatched]⟩
    · exact hot h
  exact table_bound ((prepared ran).selected worker) returned kept selected address rootLookup reach gate
    (path.frame_size.symm.trans shape) path index storage


/-- These are exactly the retained positions and exit-specific promises
    reported for the selected native leaf of this lowering. -/
def supply (l : Lowering) := ReturnBounds.Supply (InputPlan.analyze l.graph) l.effects.returned

theorem provider_frame
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (passed : (inspect l).providerTables = true)
    (worker : w ∈ (l.planWorkers reader_ kernels).workers)
    (selected : (GuardedAccess.resolve w.toProcedure pc op body none).1 = .proved)
    (address : Access.ofOp op = some a)
    (rootLookup : l.graph.procs.find? (·.decl.name == entry) = some root)
    (arity : args.size = root.decl.args.length)
    (saved : Provider.Arrival l.graph exec (supply l) root (entrySlots root args) w.proc start)
    (path : Provider.History l.graph exec (supply l) w.proc start pc s)
    (gate : Elision.dispatched w.toWorker start body)
    (index : readArg s a.index = .ok v) (storage : Elision.Storage s a.owner a.kind n) :
    v.toNat + a.width ≤ n := by
  have source := prepared ran
  obtain ⟨links,checked⟩ := Bool.and_eq_true_iff.mp passed
  have rootHere := List.mem_of_find?_eq_some rootLookup
  have shape := saved.size rootHere (by simp [entrySlots,Proc.slots,arity]) (linked_arity links (saved.member rootHere))
  have published : ReturnBounds.Issued l.graph l.effects.returned (InputPlan.analyze l.graph) := by
    rw [source.effects]
    exact ReturnBounds.issued_bodies (fun q h => ⟨linked_name links h,(linked_at links h).2.1⟩)
  have held := InputPlan.retained_at checked (supplied := supply l) (fun _ _ _ _ g => g.1)
  obtain ⟨match_,used⟩ := resolve_ordinary selected
  obtain ⟨e,claims,same,graph_,root_,inputs_,effects_⟩ := source.selected worker
  rw [Procedure.inBounds,same] at used
  have effects' : e.summary = l.effects := effects_.trans source.effects.symm
  apply Elision.provider_bound e used match_ address (root := root) (policy := exec)
    (initial := entrySlots root args) _ _ _ _ gate shape _ index storage
  · rwa [inputs_,effects',graph_]
  · rwa [inputs_,effects',graph_]
  · rwa [root_,graph_]
  · rwa [inputs_,effects',graph_]
  · rwa [inputs_,effects',graph_]

/-- A live interpreter prefix suffices. The proof places no condition
    on termination, storage bytes, or provider outputs outside the contract. -/
theorem provider_prefix
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (passed : (inspect l).providerTables = true)
    (worker : w ∈ (l.planWorkers reader_ kernels).workers)
    (selected : (GuardedAccess.resolve w.toProcedure pc op .ordinary none).1 = .proved)
    (address : Access.ofOp op = some a)
    (rootLookup : l.graph.procs.find? (·.decl.name == entry) = some root)
    (arity : args.size = root.decl.args.length)
    (contract_ : Provider.Supplies l.graph oracle (supply l))
    (reach : Provider.Prefix l.graph exec oracle root args initial host ⟨w.proc,pc,s⟩ stack mem state)
    (index : readArg s a.index = .ok v) (storage : Elision.Storage s a.owner a.kind n) :
    v.toNat + a.width ≤ n := by
  obtain ⟨start,parents,path⟩ := reach.current contract_
  exact provider_frame ran passed worker selected address rootLookup arity (Provider.Arrival.root.saved parents) path trivial index storage


/-- A non-callback provider with only by-value guarantees needs no
    extra promise about staged output values. The ABI establishes this
    contract even when the provider edits its mutable byte regions. -/
theorem staged_supply (l : Lowering) {args : Slots}
    (shape : args.size = d.args.length)
    (verified : (contract d (InputPlan.analyze l.graph) l.effects.returned).byValue = true) :
    supply l d args ok (Provider.commit d args staged ok) := by
  unfold contract at verified
  obtain ⟨previous,kept⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨previous,no⟩ := Bool.and_eq_true_iff.mp previous
  obtain ⟨_,yes⟩ := Bool.and_eq_true_iff.mp previous
  constructor
  · intro i member
    have hit := List.all_eq_true.mp kept i member
    cases slot : d.args[i]? with
    | none => simp [slot] at hit
    | some a =>
      simp only [slot,Option.any_some,Bool.and_eq_true] at hit
      have live : d.liveOnExit ok a := by cases ok <;> first | exact hit.1.2 | exact hit.2
      have len := (List.getElem?_eq_some_iff.mp slot).1
      have inside : i < (Provider.commit d args staged ok).size := by simp [Provider.commit,len]
      have initial : i < args.size := by omega
      rw [Array.getElem?_eq_getElem inside,← getElem!_pos (Provider.commit d args staged ok) i inside,Provider.commit_at slot]
      simp [live,hit.1.1,initial,getElem!_pos args i initial]
  · cases ok <;> simp [ReturnBounds.Valid,List.isEmpty_iff.mp yes,List.isEmpty_iff.mp no]

theorem abi_supply (l : Lowering) (host : Provider.Contract payload d args mem out)
    (shape : args.size = d.args.length)
    (verified : (contract d (InputPlan.analyze l.graph) l.effects.returned).byValue = true) :
    supply l d args out.ok out.slots := by
  obtain ⟨stage,_,same⟩ := host.frame
  rw [same]
  exact staged_supply l shape verified

end Vive.Core.Native.Bounds
