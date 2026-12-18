-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Core.AdmissionInstances
import Vive.Core.Disposal.Specialization
import Vive.Core.Result.Lists
import Vive.Core.TypeGrowth.Assignments
import Vive.Analysis.EraseDups

open Vive.Core.TypeBindings (substTuple)

namespace Vive.Core.AdmissionInstances

/-- An alias forwards enough arguments to recover the whole selected tuple
    under every later substitution, even across repeated parameters. -/
theorem freeTypes_determine {ts : List Ty}
    (same : substTuple (freeTypes ts) a = substTuple (freeTypes ts) b) :
    substTuple ts a = substTuple ts b := by
  apply List.map_congr_left
  intro t hit
  by_cases concrete : ts.all TypeGrowth.isGround
  · have h := List.all_eq_true.mp concrete t hit
    rw [TypeGrowth.ground h, TypeGrowth.ground h]
  apply TypeGrowth.subst_eq
  intro n hn
  apply List.map_inj_left.mp same
  apply List.mem_map_of_mem
  rw [freeParams,if_neg concrete]
  exact (mem_eraseDups ..).mpr (List.mem_flatMap.mpr ⟨t,hit,hn⟩)

/-- The safety graph follows the same selected body as concrete instantiation
    and preserves all argument places, borrow windows and both continuations. -/
theorem exact_call (row : methods.lookup callee = some implementations)
    (hit : implementations.targets.lookup (substTuple types bindings) = some target) :
    methods.select (ProcInstance.ofCall callee types bindings) = .ok ⟨target, []⟩ ∧
    calls methods named bindings (.step (.call callee types args windows) yes no) =
      .step (.call target [] args windows) yes no := by
  simp [MethodTable.select,calls,callTarget,ProcInstance.ofCall,ProcedureBindings.choose,row,hit,pure,Except.pure]

/-- A missing tuple keeps the original generic body for execution and points
    admission at that very instance's local name. -/
theorem default_call (row : methods.lookup callee = some implementations)
    (defaultBody : implementations.hasDefault = true)
    (miss : implementations.targets.lookup (substTuple types bindings) = none)
    (instanceName : named.lookup ⟨callee, substTuple types bindings⟩ = some target) :
    methods.select (ProcInstance.ofCall callee types bindings) = .ok (ProcInstance.ofCall callee types bindings) ∧
    calls methods named bindings (.step (.call callee types args windows) yes no) =
      .step (.call target (freeTypes (substTuple types bindings)) args windows) yes no := by
  simp [MethodTable.select,calls,callTarget,ProcInstance.ofCall,ProcedureBindings.choose,ProcedureBindings.receiverTarget?,
    Aliases.rename,row,miss,defaultBody,instanceName,pure,Except.pure]

/-- Without an exact override at either step, both graphs forward
    the remaining types to the worker's default. -/
theorem receiver_call (row : methods.lookup callee = some implementations)
    (miss : implementations.targets.lookup (substTuple types bindings) = none)
    (hit : implementations.receiverTarget? (substTuple types bindings) = some target)
    (defaultWorker : methods.target? target (substTuple types bindings).tail = none)
    (visit : named.lookup ⟨target, (substTuple types bindings).tail⟩ = some selected) :
    methods.select (ProcInstance.ofCall callee types bindings) =
      .ok ⟨target, (substTuple types bindings).tail⟩ ∧
    calls methods named bindings (.step (.call callee types args windows) yes no) =
      .step (.call selected (freeTypes (substTuple types bindings).tail) args windows) yes no := by
  simp [MethodTable.select,calls,callTarget,ProcInstance.ofCall,ProcedureBindings.choose,
    Aliases.rename,row,miss,hit,defaultWorker,visit,pure,Except.pure]

end Vive.Core.AdmissionInstances

namespace Vive.Core.Disposal
open AdmissionInstances

theorem alias_member {names : List (ProcInstance × String)} (found : names.lookup inst = some symbol) :
    (inst,symbol) ∈ names := by
  obtain ⟨before,after,listed,_⟩ := List.lookup_eq_some_iff.mp found
  rw [listed]
  simp

/-- Instantiation preserves every slot position and substitutes its concrete type. -/
theorem instantiate_slot {proc : CheckedProc} {inst : ProcInstance} {slot : Slot} {i : Nat}
    (atSlot : proc.decl.slots[i]? = some slot) :
    ((instantiate dispatch proc inst symbol).decl.slots[i]?).map (·.ty) =
      some (slot.ty.subst (proc.decl.params.zip inst.types)) := by
  have slots : (instantiate dispatch proc inst symbol).decl.slots =
      proc.decl.slots.map (fun s => {s with ty := s.ty.subst (proc.decl.params.zip inst.types)}) := by
    simp [instantiate,bindCalls,CheckedProc.ofCode,Proc.slots]
  simp [slots,List.getElem?_map,atSlot]

private theorem instantiate_slot_type {proc : CheckedProc} {inst : ProcInstance} {slot : Slot} {i : Nat}
    (atSlot : proc.decl.slots[i]? = some slot) :
    (instantiate dispatch proc inst symbol).decl.slots[i]!.ty =
      slot.ty.subst (proc.decl.params.zip inst.types) := by
  have typed := instantiate_slot (dispatch := dispatch) (inst := inst) (symbol := symbol) atSlot
  cases member : (instantiate dispatch proc inst symbol).decl.slots[i]? with
  | none => simp [member] at typed
  | some value =>
    rw [List.getElem!_of_getElem? member]
    simpa [member] using typed

/-- The checked graph actually contains the specialized body, with the same
    record definitions, for each named instance emitted by preparation. -/
theorem prepared_instance {p safe : Checked} {sources origins : List Proc}
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (requested : (inst,symbol) ∈ nameInstances p instances)
    (source : (p.procs.zip sources).find? (fun pair => pair.1.decl.name == inst.name) = some (proc,original)) :
    instantiate (dispatchFor p (nameInstances p instances)) proc inst symbol ∈ safe.procs ∧ safe.records = p.records := by
  have nonempty : (nameInstances p instances).isEmpty = false := by simp [List.ne_nil_of_mem requested]
  simp only [prepare,nonempty,Bool.false_and,Bool.false_eq_true,if_false,pure_bind] at prepared
  obtain ⟨rows,built,done⟩ := Result.bind_ok prepared
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj done)
  obtain ⟨pair,member,checked⟩ := Result.mapM_keeps built requested
  have eq : pair = (instantiate (dispatchFor p (nameInstances p instances)) proc inst symbol,original) := by
    simpa [view,bodyIndex,Analysis.NameIndex.first,source,pure,Except.pure] using checked.symm
  subst pair
  refine ⟨List.mem_append.mpr (.inr ?_),rfl⟩
  rw [List.unzip_fst]
  exact List.mem_map.mpr ⟨_,member,rfl⟩

/-- An original target is still found by its checked name before any generated
    aliases. Rewriting calls inside its body preserves its slots and unwind rows. -/
theorem prepared_original {p safe : Checked} {sources origins : List Proc}
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (found : p.findProc? name = some proc) :
    ∃ body, safe.findProc? name = some body ∧ body.decl = proc.decl ∧
      body.unwind = proc.unwind ∧ safe.records = p.records := by
  simp only [prepare,pure_bind] at prepared
  split at prepared
  · cases prepared
    exact ⟨proc,found,rfl,rfl,rfl⟩
  obtain ⟨rows,_,done⟩ := Result.bind_ok prepared
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj done)
  let changed := bindCalls (dispatchFor p (nameInstances p instances)) []
  refine ⟨changed proc,?_,rfl,rfl,rfl⟩
  rw [Checked.findProc?_eq] at found ⊢
  change ((p.procs.map changed ++ rows.unzip.1).find? (fun x => x.decl.name == name)) = _
  simp only [List.find?_append,List.find?_map]
  change ((p.procs.find? (fun x => x.decl.name == name)).map changed).or _ = _
  rw [found]
  rfl

/-- Exact overrides have no remaining type arguments to qualify. -/
theorem checked_exact_dispatch {p : Checked}
    (selected : p.methods.select inst = .ok ⟨target,[]⟩) :
    p.selectMethod inst = .ok ⟨target,[]⟩ := by
  simp [Checked.selectMethod,Checked.checkMethodBounds,selected,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- A default keeps the original declaration and its already checked arguments. -/
theorem checked_default_dispatch {p : Checked}
    (selected : p.methods.select inst = .ok inst) : p.selectMethod inst = .ok inst := by
  simp [Checked.selectMethod,Checked.checkMethodBounds,selected,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- Exact runtime dispatch and the prepared call both reach the original
    declared override, including when its caller has generic substitutions. -/
theorem prepared_exact_target {p safe : Checked} {sources origins : List Proc}
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (row : p.methods.lookup callee = some implementations)
    (hit : implementations.targets.lookup (substTuple types bindings) = some target)
    (found : p.findProc? target = some proc) :
    p.selectMethod (ProcInstance.ofCall callee types bindings) = .ok ⟨target,[]⟩ ∧
      calls p.methods (Aliases.index (nameInstances p instances)) bindings (.step (.call callee types args windows) yes no) =
        .step (.call target [] args windows) yes no ∧
      ∃ body, safe.findProc? target = some body ∧ body.decl = proc.decl ∧
        body.unwind = proc.unwind ∧ safe.records = p.records := by
  obtain ⟨selected,rewrite⟩ := exact_call (named := Aliases.index (nameInstances p instances)) (args := args)
    (windows := windows) (yes := yes) (no := no) row hit
  exact ⟨checked_exact_dispatch selected,rewrite,prepared_original prepared found⟩

/-- A local disposition in an exact method override respects the slot types of
    that selected source declaration on the actual safety image. -/
theorem prepared_exact_local_no_owned_resource {p safe : Checked} {sources origins : List Proc} {i : Nat}
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (row : p.methods.lookup callee = some implementations)
    (hit : implementations.targets.lookup (substTuple types bindings) = some target)
    (raw : p.findProc? target = some proc) (resolved : safe.findProc? target = some body)
    (enabled : safe.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : Disposal.Admitted safe visits)
    (restrictions : safe.callRestrictions visits .noFault = .ok faulty)
    (scan : body.filterMapReachable (Analysis.select safe faulty) = .ok sites) (selected : chosen ∈ sites)
    (obligation : body.decl.slots[i]!.ty ∈ Analysis.localTypes body chosen) :
    p.selectMethod (ProcInstance.ofCall callee types bindings) = .ok ⟨target,[]⟩ ∧
      ¬ OwnsResource p.records proc.decl.slots[i]!.ty := by
  obtain ⟨dispatch,_,checked,atName,decl,_,records⟩ := prepared_exact_target
    (args := []) (windows := []) (yes := 0) (no := 0) prepared row hit raw
  rw [resolved] at atName
  cases Option.some.inj atName
  have present : body ∈ safe.procs := List.mem_of_find?_eq_some (by simpa using resolved)
  obtain ⟨known,inferred⟩ := checked_summaries enabled accepted restrictions
  obtain ⟨_,_,deps,admitted,_⟩ := checked_local_argument inferred present scan selected obligation
  have excludes := admitted_has_no_owned_resource (Exists.intro deps admitted)
  refine ⟨dispatch,?_⟩
  rwa [records,decl] at excludes

/-- The production safety graph checks the original slot's actual substitution
    whenever its named default body selects that slot for implicit disposal. -/
theorem prepared_local_no_owned_resource {p safe : Checked} {sources origins : List Proc} {i : Nat}
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (requested : (inst,symbol) ∈ nameInstances p instances)
    (source : (p.procs.zip sources).find? (fun pair => pair.1.decl.name == inst.name) = some (proc,original))
    (atSlot : proc.decl.slots[i]? = some slot)
    (enabled : safe.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : Disposal.Admitted safe visits)
    (restrictions : safe.callRestrictions visits .noFault = .ok faulty)
    (copy : CheckedProc) (isCopy : copy = instantiate (dispatchFor p (nameInstances p instances)) proc inst symbol)
    (body : copy.filterMapReachable (Analysis.select safe faulty) = .ok sites) (selected : chosen ∈ sites)
    (obligation : copy.decl.slots[i]!.ty ∈ Analysis.localTypes copy chosen) :
    ¬ OwnsResource p.records (slot.ty.subst (proc.decl.params.zip inst.types)) := by
  subst copy
  obtain ⟨declared,records⟩ := prepared_instance prepared requested source
  obtain ⟨known,inferred⟩ := checked_summaries enabled accepted restrictions
  obtain ⟨_,_,deps,admitted,_⟩ := checked_local_argument inferred declared body selected obligation
  have excludes := admitted_has_no_owned_resource (Exists.intro deps admitted)
  rwa [records,instantiate_slot_type atSlot] at excludes

/-- A default chosen at runtime is checked through the very alias that the
    prepared call names. Its slot at the source index has the invocation's type. -/
theorem prepared_default_local_no_owned_resource {p safe : Checked} {sources origins : List Proc} {i : Nat}
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (row : p.methods.lookup callee = some implementations) (defaultBody : implementations.hasDefault = true)
    (miss : implementations.targets.lookup (substTuple types bindings) = none)
    (alias : (nameInstances p instances).lookup (ProcInstance.ofCall callee types bindings) = some symbol)
    (source : (p.procs.zip sources).find? (fun pair => pair.1.decl.name == callee) = some (proc,original))
    (atSlot : proc.decl.slots[i]? = some slot)
    (enabled : safe.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : Disposal.Admitted safe visits)
    (restrictions : safe.callRestrictions visits .noFault = .ok faulty)
    (copy : CheckedProc) (isCopy : copy = instantiate (dispatchFor p (nameInstances p instances)) proc
      (ProcInstance.ofCall callee types bindings) symbol)
    (body : copy.filterMapReachable (Analysis.select safe faulty) = .ok sites) (selected : chosen ∈ sites)
    (obligation : copy.decl.slots[i]!.ty ∈ Analysis.localTypes copy chosen) :
    p.selectMethod (ProcInstance.ofCall callee types bindings) = .ok (ProcInstance.ofCall callee types bindings) ∧
      calls p.methods (Aliases.index (nameInstances p instances)) bindings (.step (.call callee types args windows) yes no) =
        .step (.call symbol (freeTypes (substTuple types bindings)) args windows) yes no ∧
      ¬ OwnsResource p.records (slot.ty.subst (proc.decl.params.zip (ProcInstance.ofCall callee types bindings).types)) := by
  obtain ⟨dispatch,rewrite⟩ := default_call (named := Aliases.index (nameInstances p instances))
    (args := args) (windows := windows) (yes := yes) (no := no) row defaultBody miss (Aliases.index_exact alias)
  exact ⟨checked_default_dispatch dispatch,rewrite,prepared_local_no_owned_resource prepared (alias_member alias) source atSlot
    enabled accepted restrictions copy isCopy body selected obligation⟩

end Vive.Core.Disposal
