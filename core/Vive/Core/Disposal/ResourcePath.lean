import Vive.Core.Requirements.Structural
import Vive.Core.Disposal.Unwind

namespace Vive.Core.Disposal

/-- Edges follow owned storage, independently of how the checker walks a recursive type. -/
inductive OwnedEdge (records : List Record) : Ty → Ty → Prop where
  | array : OwnedEdge records (.array n t) t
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
  | array | buffer | slots | cell | compact => exact ⟨_, rfl, List.mem_cons_self⟩
  | field found ordinary visible member =>
    exact ⟨_, by simp [children,ParamStep.children,Ty.dropStep,found,ordinary,visible],
      List.mem_map_of_mem member⟩

private theorem OwnsResource.reaches (owned : OwnsResource rs t)
    (current : Analysis.Reachable.Reach roots (children rs) t) :
    ∃ u, Analysis.Reachable.Reach roots (children rs) u ∧ children rs u = .error "" := by
  induction owned with
  | here found mandatory => exact ⟨_,current,by simp [children,ParamStep.children,Ty.dropStep,found,mandatory]⟩
  | next edge _ ih =>
    obtain ⟨cs,step,member⟩ := edge.expands
    exact ih (.step current step member)

private theorem OwnsResource.scans (owned : OwnsResource rs t) :
    (Ty.dropStep rs t).any (fun | .done _ => true | _ => false) = false := by
  cases owned with
  | here found mandatory => simp [Ty.dropStep,found,mandatory]
  | next edge _ => cases edge with
    | array | buffer | slots | cell | compact => rfl
    | field found ordinary visible _ => simp [Ty.dropStep,found,ordinary,visible]

theorem owned_resource_no_disposer (owned : OwnsResource rs t) : t.dropParams rs = none := by
  obtain ⟨u,reach,bad⟩ := owned.reaches (roots := [t]) (.root List.mem_cons_self)
  have terminal := owned.scans
  unfold Ty.dropParams Ty.collectParams
  cases h : Ty.dropStep rs t with
  | none => rfl
  | some step =>
    cases step
    case done => simp [h] at terminal
    all_goals
      cases ran : Analysis.Reachable.reachableFromRoots [t] (ParamStep.children (Ty.dropStep rs)) with
      | error => rfl
      | ok found =>
        obtain ⟨_,members,closed⟩ := Analysis.Reachable.reachableFromRoots_exact ran
        obtain ⟨_,good,_⟩ := closed u ((members u).2 reach)
        change ParamStep.children (Ty.dropStep rs) u = .error "" at bad
        rw [bad] at good
        contradiction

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

private theorem keep_name {n : String} (xs seen : List String) (present : n ∈ xs ∨ n ∈ seen) :
    n ∈ List.eraseDups.loop xs seen := by
  induction xs generalizing seen with
  | nil => simpa [List.eraseDups.loop] using present
  | cons x xs ih =>
    simp only [List.eraseDups.loop]
    cases found : seen.elem x with
    | true =>
      have before : x ∈ seen := by simpa using found
      apply ih
      rcases present with first | prior
      · rcases List.mem_cons.mp first with rfl | tail
        · exact .inr before
        · exact .inl tail
      · exact .inr prior
    | false =>
      apply ih
      rcases present with first | prior
      · rcases List.mem_cons.mp first with rfl | tail
        · exact .inr List.mem_cons_self
        · exact .inl tail
      · exact .inr (List.mem_cons_of_mem _ prior)

theorem owned_parameter_in_summary (path : OwnsParam rs n t)
    (admitted : t.dropParams rs = some deps) : n ∈ deps := by
  cases path with
  | here =>
    have same : [n] = deps := Option.some.inj admitted
    simp [← same]
  | next edge path =>
    obtain ⟨cs,step,member⟩ := edge.expands
    have start : Analysis.Reachable.Reach [t] (children rs) t := .root List.mem_cons_self
    have reach := path.reaches (.step start step member)
    have scanned : (Ty.dropStep rs t).any (fun | .done _ => true | _ => false) = false := by
      cases edge with
      | array | buffer | slots | cell | compact => rfl
      | field found ordinary visible _ => simp [Ty.dropStep,found,ordinary,visible]
    unfold Ty.dropParams Ty.collectParams at admitted
    cases h : Ty.dropStep rs t with
    | none => simp [h] at admitted
    | some value =>
      cases value
      case done => simp [h] at scanned
      all_goals
        cases ran : Analysis.Reachable.reachableFromRoots [t] (ParamStep.children (Ty.dropStep rs)) with
        | error => simp [h,ran,Except.toOption] at admitted
        | ok found =>
          have seen := ((Analysis.Reachable.reachableFromRoots_exact ran).2.1 (.var n)).2 reach
          have leaf : n ∈ ParamStep.parameters (Ty.dropStep rs) (.var n) := List.mem_cons_self
          have all := List.mem_flatMap.mpr ⟨_,seen,leaf⟩
          simp [h,ran,Except.toOption] at admitted
          subst deps
          exact keep_name _ _ (.inl all)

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
