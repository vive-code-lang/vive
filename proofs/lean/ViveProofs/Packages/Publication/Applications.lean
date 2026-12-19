-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.QueryProof
import Vive.Core.TypeBindingsProof
import Vive.Core.TypeGrowth.Assignments
import ViveProofs.Packages.Publication
import ViveProofs.Typing.Producer.Protocol.InstanceKey
import ViveProofs.Packages.Declarations.Catalog

/-! VC-012. Follow applied calls from published workers into generic
    callees and through the combined bindings of a shared dependency. -/
namespace ViveProofs.Packages.Publication
open Vive.Core Vive.Compiler.Package
open AdmissionInstances (fixedChoice)
open Declarations (application)
open Vive.Analysis.Reachable

/-- A call can fix types in a later worker even if it has open operands of its own. -/
def appliedRoots (members : List Member) : List ProcInstance :=
  members.flatMap fun m =>
    (m.calls.zip (m.callTypes?.getD [])).filterMap fun (n,ts) =>
      if TypeBindings.narrows ts then some (ProcInstance.mk n ts) else none

/-- Visit each forwarded worker before its calls. Descendants share a key
    across renamings of the resulting free parameters. -/
def appliedChildren (p : Checked) (call : ProcInstance) : Result (List ProcInstance) := do
  let step := p.methods.step call ProcedureBindings.receiverTarget?
  let some target := (step.resolve call).toOption | return []
  if target.types.isEmpty then return []
  if step matches MethodChoice.forward _ then return [AdmissionInstances.canonical target]
  return ((← p.proceduresByName[target.name]!.calleesAt target.types).filter (!·.types.isEmpty)).map AdmissionInstances.canonical

private theorem zipped (sites : List (String × List Ty)) (storage : List String) :
    ((sites.map Prod.fst) ++ storage).zip (sites.map Prod.snd) = sites := by
  induction sites with
  | nil => simp
  | cons s rest ih => cases s; simp [ih]

/-- An issued worker's reachable typed calls seed the selection walk.
    Appended storage hooks do not shift the operands of those calls. -/
theorem Describes.applies (h : Describes p graph deps hidden src q without needs m)
    (worker : m ∈ members) (live : q.callSites = .ok sites) (called : (name,types) ∈ sites)
    (fixed : TypeBindings.narrows types) :
    Reach (appliedRoots members) (appliedChildren p) ⟨name,types⟩ := by
  have typed : sites.any (fun s => !s.2.isEmpty) := List.any_eq_true.mpr
    ⟨(name,types),called,by cases types <;> simp_all [TypeBindings.narrows]⟩
  obtain ⟨_,_,names,_,_,args,_⟩ := h.calls
  refine Reach.root (List.mem_flatMap.mpr ⟨m,worker,?_⟩)
  refine List.mem_filterMap.mpr ⟨(name,types),?_,by simp [fixed]⟩
  rw [names,args]
  simpa [Vive.Compiler.Package.calls,callTypes?,live,Except.toOption,typed,guard,zipped] using called

private theorem rooted {roots : List ProcInstance} (h : Reach roots next call) : ¬roots.isEmpty := by
  induction h with
  | root mem => cases roots <;> simp_all
  | step _ _ _ ih => exact ih

theorem canonical_of_ground (ground : call.types.all TypeGrowth.isGround) :
    AdmissionInstances.canonical call = call := by
  simp [AdmissionInstances.canonical,AdmissionInstances.freeParams,ground]

theorem fixed_of_ground (ground : call.types.all TypeGrowth.isGround) : fixedChoice lookup call byReceiver := by
  simp [fixedChoice,ground]

/-- A method or policy default also needs a known receiver. -/
def issuedChoice (p : Checked) (call : ProcInstance) :=
  let d := p.proceduresByName[call.name]!.decl
  fixedChoice p.methods.direct.lookup call (d.isMethod || d.policyDefault)

private theorem collected {α β γ : Type} [BEq α] [Hashable α] {out : Collected α (List γ)}
    {roots : List α} {inspect : α → β} {next : β → Result (List α)} {emit : β → List γ}
    (walk : foldFromRoots roots inspect next (fun xs row => (emit row).reverseAux xs) [] = .ok out) :
    collectFromRoots roots inspect next emit = .ok out.value.reverse := by
  rw [collectFromRoots,walk]
  rfl

/-- The image records defaults and forwarded choices exactly for reachable
    applications with a fixed choice, including all fully resolved calls.
    The ordinary method catalog handles conflicts between exact bindings. -/
theorem recorded_iff {prior : Option ProcInstance}
    (capture : ∃ calls, closedChoices p members = .ok (choices,calls)) :
    (call,prior) ∈ choices.getD [] ↔
    Reach (appliedRoots members) (appliedChildren p) call ∧
    issuedChoice p call ∧
    p.methods.step call ProcedureBindings.receiverTarget? =
      prior.elim .original .forward := by
  obtain ⟨_,capture⟩ := capture
  unfold closedChoices at capture
  dsimp only at capture
  split at capture
  next empty =>
    cases Except.ok.inj capture
    constructor
    · intro none; cases none
    · intro applied; exact (rooted applied.1 empty).elim
  simp only [pure_bind] at capture
  obtain ⟨rows,got,end_⟩ := Result.bind_ok capture
  obtain ⟨order,walk,taken⟩ := collectFromRoots_ok.mp (collected got)
  have reached : reachableFromRoots (appliedRoots members) (appliedChildren p) = .ok order := by
    rw [← walk]
    congr 1
    funext req
    dsimp only [appliedChildren,Function.comp_apply,MethodIndex.read,MethodTable.direct]
    cases p.methods.step req ProcedureBindings.receiverTarget? <;> rfl
  have same : choices.getD [] = rows.value.reverse := by
    cases Except.ok.inj end_
    cases rows.value <;> rfl
  rw [same,taken,List.mem_flatMap]
  constructor
  · rintro ⟨req,visited,emitted⟩
    have path := ((reachableFromRoots_exact reached).2.1 req).mp visited
    dsimp only [Function.comp_apply,MethodIndex.read,MethodTable.direct] at emitted
    by_cases known : issuedChoice p req <;> dsimp only [issuedChoice,MethodTable.direct] at known
    · cases chose : p.methods.step req ProcedureBindings.receiverTarget? <;>
        rw [known,chose] at emitted <;> simp at emitted
      all_goals obtain ⟨rfl,rfl⟩ := emitted; exact ⟨path,known,chose⟩
    · simp [known] at emitted
  · rintro ⟨path,known,choice⟩
    refine ⟨call,((reachableFromRoots_exact reached).2.1 call).mpr path,?_⟩
    dsimp only [Function.comp_apply,MethodIndex.read,MethodTable.direct]
    dsimp only [issuedChoice,MethodTable.direct] at known
    rw [choice,known]
    cases prior <;> simp

/-- When a supplier retains the producer's choice rows, a successful
    merge preserves each selection. -/
theorem ImageRows.preserved {prior : Option ProcInstance}
    (issued : ImageRows s lib image) (inside : supplier ∈ units)
    (included : image.choices?.getD [] ⊆ supplier.choices?.getD [])
    (merged : coalesce units = .ok out)
    (path : Reach (appliedRoots image.members) (appliedChildren s.checked) call)
    (known : issuedChoice s.checked call)
    (choice : s.checked.methods.step call ProcedureBindings.receiverTarget? =
      prior.elim .original .forward) :
    fixedChoice out.methods.direct.lookup call false ∧ application out.methods call = application s.checked.methods call := by
  have hit := (recorded_iff issued.choices).mpr ⟨path,known,choice⟩
  obtain ⟨fixed,selected⟩ := (Declarations.coalesced merged).applications supplier inside (call,prior) (included hit)
  refine ⟨fixed,?_⟩
  rw [selected]
  simp only [application,choice]
  cases prior <;> rfl

/-- No substitution of the remaining parameters can change an exact target. -/
theorem fixed_exact {methods : MethodTable} (h : fixedChoice methods.direct.lookup call byReceiver) (bs) :
    methods.target? call.name (TypeBindings.substTuple call.types bs) = methods.target? call.name call.types := by
  by_cases ground : call.types.all TypeGrowth.isGround
  · have eq : TypeBindings.substTuple call.types bs = call.types :=
      (List.map_congr_left fun _ mem => TypeGrowth.ground ((List.all_eq_true.mp ground) _ mem)).trans (List.map_id _)
    rw [eq]
  unfold MethodTable.target?
  cases row : methods.lookup call.name
  · rfl
  next b =>
    have excluded : ¬ b.mayOverride call.types := by
      simp [fixedChoice,ground,row] at h
      exact Bool.eq_false_iff.mp h.2
    have miss (env) : b.targets.lookup (TypeBindings.substTuple call.types env) = none := by
      apply List.lookup_eq_none_iff.mpr
      intro pair hit
      apply bne_iff_ne.mpr
      intro same
      exact excluded (TypeBindings.override_iff.mpr ⟨pair,hit,env,same⟩)
    simpa [TypeBindings.substTuple,Ty.subst_empty] using (miss bs).trans (miss []).symm

private theorem family_args (hit : ProcedureBindings.familyTarget? row ts = some (target,args)) :
    ∃ ctor ys, ts = Ty.named ctor args :: ys := by
  unfold ProcedureBindings.familyTarget? at hit
  split at hit
  · contradiction
  split at hit
  case h_2 => contradiction
  rename_i ctor ts' ys
  simp [guard] at hit
  simp only [Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,_,_,_,_,rfl⟩ := hit
  exact ⟨ctor,ys,rfl⟩

/-- A default keeps all arguments. A receiver implementation takes the suffix.
    A nominal family instead takes the receiver's own type arguments. If they
    coincide with the suffix of a ground receiver, substitution leaves both fixed. -/
private theorem fixed_dispatch {methods : MethodTable} (h : fixedChoice methods.direct.lookup call byReceiver)
    (selected : application methods call = .ok dest)
    (shape : dest.types = call.types ∨ ∃ r, call.types = r :: dest.types ∧ TypeGrowth.isGround r) (bs) :
    application methods (ProcInstance.ofCall call.name call.types bs) = .ok (ProcInstance.ofCall dest.name dest.types bs) := by
  have stable := fixed_exact h bs
  obtain ⟨name,ts⟩ := call
  change application methods ⟨name,TypeBindings.substTuple ts bs⟩ = _
  unfold application MethodTable.step at selected ⊢
  cases row : methods.lookup name <;> simp only [row] at selected
  · cases selected; rfl
  next b =>
    simp only [MethodTable.target?,row,Option.bind] at stable
    simp only [ProcedureBindings.choose,stable] at selected ⊢
    cases exact_ : b.targets.lookup ts <;> simp only [exact_] at selected
    case some n => cases selected; rfl
    cases recv : b.receiverTarget? ts <;> simp only [recv] at selected
    case some n =>
      cases selected
      cases ts with
      | nil => simp [ProcedureBindings.receiverTarget?] at recv
      | cons receiver args =>
        have keep : receiver.subst bs = receiver := by
          rcases shape with same | ⟨r,e,ground⟩
          · simp at same
          · exact (List.cons.inj e).1 ▸ TypeGrowth.ground ground
        have hit : b.receiverTarget? (TypeBindings.substTuple (receiver :: args) bs) = some n := by
          simpa [TypeBindings.substTuple,ProcedureBindings.receiverTarget?,keep] using recv
        rw [hit]
        rfl
    by_cases fallback : b.hasDefault
    · simp only [fallback,if_true] at selected; cases selected
      simp [fallback,ProcedureBindings.receiverTarget?,ProcInstance.ofCall,TypeBindings.substTuple]
    simp only [fallback,if_false] at selected
    cases fam : b.familyTarget? ts <;> simp only [fam] at selected
    · cases selected
    next pair =>
      obtain ⟨n,args⟩ := pair
      cases selected
      obtain ⟨ctor,ys,form⟩ := family_args fam
      rcases shape with same | ⟨receiver,e,ground⟩
      · have bad := congrArg sizeOf (same.trans form)
        simp only [List.cons.sizeOf_spec,Ty.named.sizeOf_spec] at bad
        omega
      · have named : receiver = Ty.named ctor args := (List.cons.inj (e.symm.trans form)).1
        have keep := TypeGrowth.ground (env := bs) ground
        have argsEq : TypeBindings.substTuple args bs = args := by
          rw [named,Ty.subst] at keep
          exact (Ty.named.inj keep).2
        have actual : TypeBindings.substTuple ts bs = ts := by
          change ts = receiver :: args at e
          rw [e]
          change receiver.subst bs :: TypeBindings.substTuple args bs = _
          rw [keep,argsEq]
        rw [actual,recv]
        simp [fallback,fam,ProcInstance.ofCall]
        exact argsEq.symm

private theorem entered {methods : MethodTable} (first : application methods call = .ok worker)
    (body : application methods worker = .ok worker) : methods.select call = .ok worker := by
  unfold application at first
  dsimp only [MethodTable.select,MethodTable.choice,MethodLookup.choice,MethodTable.direct]
  cases step : methods.step call ProcedureBindings.receiverTarget? <;>
    simp only [step,MethodChoice.resolve] at first
  case forward w =>
    cases first
    cases second : methods.target? worker.name worker.types
    · simp [MethodChoice.enter,second]
    rename_i dest
    have exact_ : methods.step worker ProcedureBindings.receiverTarget? = .exact dest := by
      unfold MethodTable.target? at second
      cases row : methods.lookup worker.name <;> simp [row] at second
      simp [MethodTable.step,row,ProcedureBindings.choose,second]
    simpa only [MethodChoice.enter,second,application,exact_,MethodChoice.resolve] using body
  all_goals cases first <;> rfl

/-- Every recorded default keeps its own body under the merged policy,
    for every simultaneous substitution of its remaining parameters. -/
theorem merged_default (merged : coalesce units = .ok out)
    (inside : supplier ∈ units) (hit : (call,none) ∈ supplier.choices?.getD []) (bs) :
    let actual := ProcInstance.ofCall call.name call.types bs
    out.methods.select actual = .ok actual := by
  obtain ⟨fixed,selected⟩ := (Declarations.coalesced merged).applications supplier inside (call,none) hit
  have step := fixed_dispatch fixed selected (.inl rfl) bs
  exact entered step step

/-- For a ground receiver, a recorded route forwards precisely the
    substituted suffix even when the worker can select another body. -/
theorem merged_invocation (merged : coalesce units = .ok out)
    (inside : supplier ∈ units) (ground : TypeGrowth.isGround receiver)
    (hit : (⟨name,receiver :: args⟩,some ⟨target,args⟩) ∈ supplier.choices?.getD []) (bs) :
    application out.methods (ProcInstance.ofCall name (receiver :: args) bs) =
      .ok (ProcInstance.ofCall target args bs) := by
  obtain ⟨fixed,sel⟩ := (Declarations.coalesced merged).applications supplier inside _ hit
  exact fixed_dispatch fixed sel (.inr ⟨receiver,rfl,ground⟩) bs

/-- Recording the worker's default as well fixes the final body for
    every substitution of the receiver's remaining parameters. -/
theorem merged_receiver (merged : coalesce units = .ok out)
    (inside : supplier ∈ units) (ground : TypeGrowth.isGround receiver)
    (hit : (⟨name,receiver :: args⟩,some ⟨target,args⟩) ∈ supplier.choices?.getD [])
    (inner : (AdmissionInstances.canonical ⟨target,args⟩,none) ∈ supplier.choices?.getD []) (bs) :
    out.methods.select (ProcInstance.ofCall name (receiver :: args) bs) =
      .ok (ProcInstance.ofCall target args bs) := by
  apply entered (merged_invocation merged inside ground hit bs)
  obtain ⟨fixed,sel⟩ := (Declarations.coalesced merged).applications supplier inside _ inner
  let i := ProcInstance.mk target args
  let labels := (List.range (AdmissionInstances.freeParams args).length).map toString
  let env := labels.zip (TypeBindings.substTuple (AdmissionInstances.freeTypes args) bs)
  have keep : (AdmissionInstances.canonical i).name = target := by
    unfold AdmissionInstances.canonical
    dsimp only
    split <;> rfl
  have actual : TypeBindings.substTuple (AdmissionInstances.canonical i).types env =
      TypeBindings.substTuple args bs := AdmissionInstances.canonical_subst i bs
  have step := fixed_dispatch fixed sel (.inl rfl) env
  simpa only [ProcInstance.ofCall,Option.getD_none,show ProcInstance.mk target args = i from rfl,keep,actual] using step

end ViveProofs.Packages.Publication
