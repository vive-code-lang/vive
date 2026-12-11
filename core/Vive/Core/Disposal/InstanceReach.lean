-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Disposal.Issued
import Vive.Core.Result.Lists

namespace Vive.Core.ProcInstance

abbrev Reach := @Analysis.Reachable.Reach ProcInstance
theorem reachableFromRoots_exact {roots found : List ProcInstance}
    {callees : ProcInstance → Result (List ProcInstance)} (returned : reachableFromRoots roots callees = .ok found) :
    found.Nodup ∧ (∀ i, i ∈ found ↔ Reach roots callees i) ∧
      ∀ i ∈ found, ∃ cs, callees i = .ok cs ∧ ∀ j ∈ cs, j ∈ found :=
  Analysis.Reachable.reachableFromRoots_exact returned

end Vive.Core.ProcInstance

namespace Vive.Core

/-- A path from a monomorphic source entry along concretely selected callees. -/
def Checked.MethodPath (p : Checked) : ProcInstance → Prop :=
  ProcInstance.Reach (p.procs.filterMap fun q =>
    if q.decl.params.isEmpty then some ⟨q.decl.name,[]⟩ else none) p.methodCallees

theorem Checked.MethodPath.entry {p : Checked} (declared : q ∈ p.procs)
    (closed : q.decl.params.isEmpty = true) : p.MethodPath ⟨q.decl.name,[]⟩ :=
  .root (List.mem_filterMap.mpr ⟨q,declared,by simp [closed]⟩)

theorem Checked.MethodPath.call {p : Checked} (reached : p.MethodPath parent)
    (body : p.findProc? parent.name = some proc)
    (called : proc.calleesAt parent.types = .ok requested)
    (selected : p.selectCallees requested = .ok children) (member : child ∈ children) :
    p.MethodPath child := by
  apply Analysis.Reachable.Reach.step reached _ member
  simp only [Checked.methodCallees,body,called,selected,Bind.bind,Except.bind,Except.mapError]

/-- The method checker visits precisely the source-rooted concrete call paths. -/
theorem Checked.methodInstances_exact {p : Checked}
    (enabled : p.methods.isEmpty = false) (reported : p.methodInstances = .ok found) :
    found.Nodup ∧ (∀ i, i ∈ found ↔ p.MethodPath i) ∧
      ∀ i ∈ found, ∃ children, p.methodCallees i = .ok children ∧ ∀ j ∈ children, j ∈ found := by
  simp only [Checked.methodInstances,enabled,Bool.false_and,Bool.false_eq_true,if_false,pure_bind] at reported
  exact ProcInstance.reachableFromRoots_exact reported

namespace Disposal
open AdmissionInstances

/-- Ordinary acceptance prepares every reached instance whenever its method table requires specialization. -/
theorem checked_prepared_path {program : Program} {raw : Checked}
    (accepted : check program = .ok raw) (enabled : raw.methods.preparesInstances = true)
    (path : raw.MethodPath inst) :
    ∃ sources instances safe visits origins,
      SafetyImage raw safe visits ∧ raw.methodInstances = .ok instances ∧
      prepare raw instances sources = .ok (safe,visits,origins) ∧ inst ∈ instances := by
  have nonempty : raw.methods.isEmpty = false := by
    cases h : raw.methods with
    | nil => simp [MethodTable.preparesInstances,h] at enabled
    | cons => rfl
  obtain ⟨safe,visits,image⟩ := checked_safety_image accepted
  have complete := image
  obtain ⟨sources,instances,enumerated,route,_⟩ := image
  obtain ⟨origins,prepared⟩ := (by simpa [enabled] using route :
    ∃ origins, prepare raw instances sources = .ok (safe,visits,origins))
  exact ⟨sources,instances,safe,visits,origins,complete,enumerated,prepared,
    ((Checked.methodInstances_exact nonempty enumerated).2.1 inst).mpr path⟩

/-- Normal source acceptance supplies the same concrete instantiation to both
    method preparation and the disposal pass for a reachable default call. -/
theorem checked_default_path {program : Program} {raw : Checked}
    (accepted : check program = .ok raw) (row : raw.methods.lookup callee = some implementations)
    (hasDefault : implementations.hasDefault = true) (path : raw.MethodPath inst) :
    ∃ sources instances safe visits origins,
      SafetyImage raw safe visits ∧ raw.methodInstances = .ok instances ∧
      prepare raw instances sources = .ok (safe,visits,origins) ∧ inst ∈ instances := by
  have registered : (callee,implementations) ∈ raw.methods := by
    obtain ⟨before,after,listed,_⟩ := List.lookup_eq_some_iff.mp row
    rw [listed]
    simp
  have enabled : raw.methods.any (·.2.hasDefault) = true :=
    List.any_eq_true.mpr ⟨_,registered,hasDefault⟩
  exact checked_prepared_path accepted (prepares_of_default enabled) path

/-- Reachability from an actual monomorphic entry suffices for exact default
    dispatch and resource exclusion at the specialized checked slot. -/
theorem reached_default_disposal {program : Program} {raw : Checked}
    (accepted : check program = .ok raw) (row : raw.methods.lookup callee = some implementations)
    (hasDefault : implementations.hasDefault = true)
    (miss : implementations.targets.lookup (actualTypes bindings types) = none)
    (path : raw.MethodPath (ProcInstance.ofCall callee types bindings))
    (typed : (ProcInstance.ofCall callee types bindings).types.isEmpty = false) :
    ∃ sources instances safe visits origins,
      raw.methodInstances = .ok instances ∧ prepare raw instances sources = .ok (safe,visits,origins) ∧
      ∀ {proc : CheckedProc} {original : Proc} {i : Nat} {slot : Slot}, (raw.procs.zip sources).find? (fun pair => pair.1.decl.name == callee) =
          some (proc,original) → proc.decl.slots[i]? = some slot →
        ∃ (symbol : String) (copy : CheckedProc),
          raw.selectMethod (ProcInstance.ofCall callee types bindings) = .ok (ProcInstance.ofCall callee types bindings) ∧
          calls raw.methods (.ofList (nameInstances raw instances)) bindings (.step (.call callee types args windows) yes no) =
            .step (.call symbol [] args windows) yes no ∧ safe.findProc? symbol = some copy ∧
          ∀ {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site},
            safe.callRestrictions visits .noFault = .ok faulty →
            copy.filterMapReachable (Analysis.select safe faulty) = .ok sites → chosen ∈ sites →
            copy.decl.slots[i]!.ty ∈ Analysis.localTypes copy chosen →
            ¬ OwnsResource raw.records (slot.ty.subst (proc.decl.params.zip (ProcInstance.ofCall callee types bindings).types)) := by
  obtain ⟨sources,instances,safe,visits,origins,image,enumerated,prepared,member⟩ :=
    checked_default_path accepted row hasDefault path
  refine ⟨sources,instances,safe,visits,origins,enumerated,prepared,?_⟩
  intro proc original i slot source atSlot
  exact resolved_default_disposal image prepared row hasDefault miss member typed source atSlot

/-- A completed concrete traversal qualifies the implementation of each requested call. -/
theorem reached_call_dispatch {p : Checked} (enumerated : p.methodInstances = .ok instances)
    (active : p.methods.isEmpty = false) (reached : p.MethodPath parent)
    (body : p.findProc? parent.name = some proc)
    (sites : proc.calleesAt parent.types = .ok requests)
    (member : request ∈ requests) (choice : p.methods.select request = .ok target) :
    p.selectMethod request = .ok target ∧ p.checkMethodBounds request target = .ok () ∧ target ∈ instances := by
  obtain ⟨_,paths,closed⟩ := Checked.methodInstances_exact active enumerated
  obtain ⟨children,actual,included⟩ := closed parent ((paths parent).mpr reached)
  have selected : p.selectCallees requests = .ok children := by
    cases result : p.selectCallees requests with
    | error e =>
      simp only [Checked.methodCallees,body,sites,result,Bind.bind,Except.bind,Except.mapError] at actual
      cases actual
    | ok cs =>
      simpa only [Checked.methodCallees,body,sites,result,Bind.bind,Except.bind,Except.mapError] using actual
  obtain ⟨child,found,dispatch⟩ := Result.mapM_keeps (by simpa [Checked.selectCallees,active] using selected :
    requests.mapM p.selectMethod = .ok children) member
  cases bounds : p.checkMethodBounds request target with
  | error e => simp [Checked.selectMethod,choice,bounds,Bind.bind,Except.bind] at dispatch
  | ok value =>
    cases value
    have same : target = child := by simpa [Checked.selectMethod,choice,bounds,Bind.bind,Except.bind,Pure.pure,Except.pure] using dispatch
    subst child
    exact ⟨dispatch,rfl,included _ found⟩

/-- On a source-rooted call to an open receiver, the constraints pass on the actual
    forwarded types. The rewritten call names the very concrete body checked for disposal. -/
theorem reached_receiver_disposal {program : Program} {raw : Checked}
    (accepted : check program = .ok raw) (path : raw.MethodPath parent)
    (parentBody : raw.findProc? parent.name = some caller)
    (sites : caller.calleesAt parent.types = .ok requests)
    (member : (⟨callee,actualTypes bindings types⟩ : ProcInstance) ∈ requests)
    (row : raw.methods.lookup callee = some implementations)
    (miss : implementations.targets.lookup (actualTypes bindings types) = none)
    (receiver : implementations.receiverTarget? (actualTypes bindings types) = some target)
    (forwarded : (actualTypes bindings types).tail.isEmpty = false) :
    let request : ProcInstance := ⟨callee,actualTypes bindings types⟩
    let impl : ProcInstance := ⟨target,request.types.tail⟩
    ∃ sources instances safe visits origins symbol,
      raw.selectMethod request = .ok impl ∧ raw.checkMethodBounds request impl = .ok () ∧
      raw.methodInstances = .ok instances ∧ impl ∈ instances ∧ SafetyImage raw safe visits ∧
      prepare raw instances sources = .ok (safe,visits,origins) ∧
      calls raw.methods (.ofList (nameInstances raw instances)) bindings (.step (.call callee types args windows) yes no) =
        .step (.call symbol [] args windows) yes no ∧
      ∀ {proc : CheckedProc} {original : Proc},
        (raw.procs.zip sources).find? (fun pair => pair.1.decl.name == target) = some (proc,original) →
        let copy := instantiate (dispatchFor raw (nameInstances raw instances)) proc impl symbol
        safe.findProc? symbol = some copy ∧
        ∀ {i : Nat} {slot : Slot}, proc.decl.slots[i]? = some slot →
          ∀ {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site},
            safe.callRestrictions visits .noFault = .ok faulty →
            copy.filterMapReachable (Analysis.select safe faulty) = .ok sites → chosen ∈ sites →
            copy.decl.slots[i]!.ty ∈ Analysis.localTypes copy chosen →
            ¬ OwnsResource raw.records (slot.ty.subst (proc.decl.params.zip impl.types)) := by
  dsimp only
  have registered : (callee,implementations) ∈ raw.methods := by
    obtain ⟨before,after,listed,_⟩ := List.lookup_eq_some_iff.mp row
    rw [listed]
    simp
  have available : implementations.receivers.isEmpty = false := by
    cases table : implementations.receivers with
    | cons => rfl
    | nil =>
      cases fallback : implementations.hasDefault <;> cases head : (actualTypes bindings types).head? <;>
        simp [ProcedureBindings.receiverTarget?,fallback,head,table,List.lookup] at receiver
  have active : raw.methods.isEmpty = false := by
    cases listed : raw.methods with
    | nil => simp [listed] at registered
    | cons => rfl
  have enabled : raw.methods.preparesInstances = true :=
    List.any_eq_true.mpr ⟨(callee,implementations),registered,by simp [available]⟩
  obtain ⟨sources,instances,safe,visits,origins,image,enumerated,prepared,_⟩ := checked_prepared_path accepted enabled path
  have choice : raw.methods.select ⟨callee,actualTypes bindings types⟩ = .ok ⟨target,(actualTypes bindings types).tail⟩ := by
    simp [MethodTable.select,ProcedureBindings.choose,row,miss,receiver,pure] <;> rfl
  obtain ⟨dispatch,bounds,called⟩ := reached_call_dispatch enumerated active path parentBody sites member choice
  obtain ⟨symbol,alias⟩ := enumerated_instance_named (p := raw) called forwarded
  obtain ⟨_,rewrite⟩ := receiver_call (named := .ofList (nameInstances raw instances))
    (args := args) (windows := windows) (yes := yes) (no := no) row miss receiver alias
  refine ⟨sources,instances,safe,visits,origins,symbol,dispatch,bounds,enumerated,called,image,prepared,rewrite,?_⟩
  intro proc original source
  have covered : ((⟨target,(actualTypes bindings types).tail⟩ : ProcInstance),symbol) ∈ nameInstances raw instances := by
    obtain ⟨before,after,listed,_⟩ := List.lookup_eq_some_iff.mp alias
    rw [listed]
    simp
  obtain ⟨declared,records⟩ := prepared_instance prepared covered source
  refine ⟨prepared_alias_lookup prepared covered source,?_⟩
  intro i slot whereSlot faulty sites chosen restrictions scan selected obligation
  have excluded := image.local_no_owned_resource restrictions declared scan selected obligation
  have fields := instantiate_slot (dispatch := dispatchFor raw (nameInstances raw instances))
    (inst := (⟨target,(actualTypes bindings types).tail⟩ : ProcInstance)) (symbol := symbol) whereSlot
  cases located : (instantiate (dispatchFor raw (nameInstances raw instances)) proc
      ⟨target,(actualTypes bindings types).tail⟩ symbol).decl.slots[i]? with
  | none => simp [located] at fields
  | some actual =>
    have same : actual.ty = slot.ty.subst (proc.decl.params.zip (actualTypes bindings types).tail) :=
      Option.some.inj (by simpa only [located,Option.map_some] using fields)
    rwa [records,List.getElem!_of_getElem? located,same] at excluded

end Disposal
end Vive.Core
