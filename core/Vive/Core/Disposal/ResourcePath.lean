import Vive.Core.Requirements.StructuralProof
import Vive.Core.Disposal.Unwind

namespace Vive.Core.Disposal

/-- Edges follow owned storage, independently of how the checker walks a recursive type. -/
inductive OwnedEdge (records : List Record) : Ty → Ty → Prop where
  | array : OwnedEdge records (.array n t) t
  | arrayPrefix : OwnedEdge records (.arrayPrefix n t) t
  | buffer : OwnedEdge records (.buf t) t
  | slots : OwnedEdge records (.slots t) t
  | cell : OwnedEdge records (.cell t) t
  | compact : OwnedEdge records (.compact t) t
  | field (found : records.find? (·.name == name) = some decl)
      (ordinary : decl.isResource = false) (visible : decl.isHostOwned = false)
      (member : f ∈ decl.fieldsAt args) : OwnedEdge records (.named name args) f.ty

/-- A resource reachable through any finite sequence of owned edges. The same
    record specialization may appear any number of times in this definition. -/
inductive OwnsResource (records : List Record) : Ty → Prop where
  | here (found : records.find? (·.name == name) = some decl)
      (mandatory : decl.isResource = true) : OwnsResource records (.named name args)
  | next : OwnedEdge records t child → OwnsResource records child → OwnsResource records t

/-- A finite ownership path to an open type parameter, following the same fields and
    storage constructors as `OwnsResource`. -/
inductive OwnsParam (records : List Record) (name : String) : Ty → Prop where
  | here : OwnsParam records name (.var name)
  | next : OwnedEdge records t child → OwnsParam records name child → OwnsParam records name t

private abbrev children (records : List Record) := ParamStep.children (Ty.dropStep records)

private theorem OwnedEdge.expands (edge : OwnedEdge rs t child) :
    ∃ cs, children rs t = .ok cs ∧ child ∈ cs := by
  cases edge with
  | array | arrayPrefix | buffer | slots | cell | compact => exact ⟨_, rfl, List.mem_cons_self⟩
  | field found ordinary visible member =>
    exact ⟨_, by simp [children,ParamStep.children,Ty.dropStep,Ty.dropStepWith,findDecl?_eq,found,ordinary,visible],
      List.mem_map_of_mem member⟩

private theorem OwnsResource.reaches (owned : OwnsResource rs t)
    (current : Analysis.Reachable.Reach roots (children rs) t) :
    ∃ u, Analysis.Reachable.Reach roots (children rs) u ∧ children rs u = .error "" := by
  induction owned with
  | here found mandatory => exact ⟨_,current,by simp [children,ParamStep.children,Ty.dropStep,Ty.dropStepWith,findDecl?_eq,found,mandatory]⟩
  | next edge _ ih =>
    obtain ⟨cs,step,member⟩ := edge.expands
    exact ih (.step current step member)

theorem owned_resource_no_disposer (owned : OwnsResource rs t) : t.dropParams rs = none := by
  obtain ⟨u,reach,bad⟩ := owned.reaches (roots := [t]) (.root List.mem_cons_self)
  cases h : t.dropParams rs with
  | none => rfl
  | some _ =>
    have valid := (Ty.collectParams_covers h reach).1
    cases step : Ty.dropStep rs u with
    | none => simp [step] at valid
    | some x => cases x <;> simp [children,ParamStep.children,step] at bad

theorem admitted_has_no_owned_resource (admitted : ∃ deps, t.dropParams rs = some deps) :
    ¬ OwnsResource rs t := by
  rintro owned
  obtain ⟨deps,ok⟩ := admitted
  rw [owned_resource_no_disposer owned] at ok
  contradiction

private theorem OwnsParam.reaches (path : OwnsParam rs n t)
    (current : Analysis.Reachable.Reach roots (children rs) t) :
    Analysis.Reachable.Reach roots (children rs) (.var n) := by
  induction path with
  | here => exact current
  | next edge _ ih =>
    obtain ⟨cs,step,member⟩ := edge.expands
    exact ih (.step current step member)

theorem owned_parameter_in_summary (path : OwnsParam rs n t)
    (admitted : t.dropParams rs = some deps) : n ∈ deps :=
  (Ty.collectParams_covers admitted (path.reaches (.root List.mem_cons_self))).2 n List.mem_cons_self

/-- An accepted explicit drop never consumes a nested mandatory resource. -/
theorem checked_drop_no_owned_resource {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {slot : Nat}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : Disposal.Admitted p instances)
    (restrictions : p.callRestrictions instances .noFault = .ok faulty) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (instruction : Analysis.instruction chosen = .step (.drop slot) yes no) :
    ¬ OwnsResource p.records proc.decl.slots[slot]!.ty :=
  admitted_has_no_owned_resource (checked_drop_slot enabled accepted restrictions declared body selected instruction)

/-- The same prohibition holds when a fault unwinds a slot retained by its caller. -/
theorem checked_unwind_no_owned_resource {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {slot : Nat}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : Disposal.Admitted p instances)
    (restrictions : p.callRestrictions instances .noFault = .ok faulty) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (transferred : Analysis.transferred chosen = some passed)
    (onUnwind : slot ∈ (proc.unwindAt (Analysis.pc chosen))) (retained : slot ∉ passed) :
    ¬ OwnsResource p.records proc.decl.slots[slot]!.ty :=
  admitted_has_no_owned_resource
    (checked_unwind_slot enabled accepted restrictions declared body selected transferred onUnwind retained)

/-- At a checked call, the callee's disposal requirement excludes every finite
    owned path to a resource from the corresponding actual type. -/
theorem checked_call_no_owned_resource {p : Checked} {proc : CheckedProc} {sites : List Analysis.Site}
    {chosen : Analysis.Site} {faulty : CallRestrictions} {name formal : String} {t : Ty}
    (inferred : Analysis.Solution p faulty known) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (call : Analysis.instruction chosen = .step (.call name args actuals windows) yes no)
    (resolved : Analysis.bindings chosen = some binds) (bound : (formal,t) ∈ binds)
    (required : formal ∈ (known.lookup name).getD []) :
    ¬ OwnsResource p.records t := by
  obtain ⟨_,_,deps,permitted,_⟩ :=
    checked_call_argument inferred declared body selected call resolved bound required
  exact admitted_has_no_owned_resource ⟨deps,permitted⟩

end Vive.Core.Disposal
