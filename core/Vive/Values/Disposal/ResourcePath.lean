import Vive.Values.Disposal.Unwind

namespace Vive.Values.Disposal

/-- A finite ownership path to a declared resource. Record fields use their actual
    type arguments. Each nominal specialization appears at most once on the path.
    Borrowed views and opaque host-owned records have no traversable fields. -/
private inductive ResourcePath (records : List Record) : List Ty → Ty → Prop where
  | resource (found : records.find? (·.name == name) = some decl)
      (mandatory : decl.isResource = true) : ResourcePath records active (.named name args)
  | buffer : ResourcePath records active t → ResourcePath records active (.buf t)
  | slots : ResourcePath records active t → ResourcePath records active (.slots t)
  | compact : ResourcePath records active t → ResourcePath records active (.compact t)
  | field (found : records.find? (·.name == name) = some decl)
      (ordinary : decl.isResource = false) (visible : decl.isHostOwned = false)
      (fresh : .named name args ∉ active) (member : f ∈ decl.fieldsAt args)
      (child : ResourcePath records (.named name args :: active) f.ty) :
      ResourcePath records active (.named name args)

/-- Edges follow owned storage, independently of how the checker walks a recursive type. -/
inductive OwnedEdge (records : List Record) : Ty → Ty → Prop where
  | buffer : OwnedEdge records (.buf t) t
  | slots : OwnedEdge records (.slots t) t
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

private theorem ResourcePath.restrict (path : ResourcePath records active t)
    (within : ∀ x ∈ smaller, x ∈ active) : ResourcePath records smaller t := by
  induction path generalizing smaller with
  | resource found mandatory => exact .resource found mandatory
  | buffer _ ih => exact .buffer (ih within)
  | slots _ ih => exact .slots (ih within)
  | compact _ ih => exact .compact (ih within)
  | field found ordinary visible fresh member _ ih =>
    apply ResourcePath.field found ordinary visible (fun present => fresh (within _ present)) member
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (within x rest)

/-- Insert an ancestor into an existing simple path. Encountering that ancestor
    again gives a direct suffix back to the resource, so the cycle can be erased. -/
private theorem ResourcePath.insertAncestor (path : ResourcePath records active t)
    (split : active = before ++ after) (ancestor : Ty) :
    ResourcePath records (before ++ ancestor :: after) t ∨ ResourcePath records after ancestor := by
  induction path generalizing before after with
  | resource found mandatory => exact .inl (.resource found mandatory)
  | buffer _ ih => exact (ih split).imp ResourcePath.buffer id
  | slots _ ih => exact (ih split).imp ResourcePath.slots id
  | compact _ ih => exact (ih split).imp ResourcePath.compact id
  | @field name decl active args f found ordinary visible fresh member child ih =>
    subst active
    by_cases same : Ty.named name args = ancestor
    · subst ancestor
      right
      apply (ResourcePath.field found ordinary visible fresh member child).restrict
      exact fun x hx => List.mem_append.mpr (.inr hx)
    · rcases ih (before := .named name args :: before) (after := after) rfl with rest | cycle
      · left
        apply ResourcePath.field found ordinary visible _ member rest
        simpa [List.mem_append, same] using fresh
      · exact .inr cycle

private theorem OwnsResource.simple (owned : OwnsResource records t) : ResourcePath records [] t := by
  induction owned with
  | here found mandatory => exact .resource found mandatory
  | next edge _ ih =>
    cases edge with
    | buffer => exact .buffer ih
    | slots => exact .slots ih
    | compact => exact .compact ih
    | @field name decl args f found ordinary visible member =>
      rcases ih.insertAncestor (before := []) (after := []) rfl (.named name args) with child | cycle
      · exact .field found ordinary visible (by simp) member child
      · exact cycle

private theorem failed_member {f : α → Option β} {xs : List α}
    (member : x ∈ xs) (failed : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => cases member
  | cons a rest ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp member with same | later
    · subst x
      simp [failed]
    · cases head : f a <;> simp [head, ih later]

private theorem collect_resource_path (step : Ty → Option ParamStep)
    (resource : ∀ {name args r}, records.find? (·.name == name) = some r →
        r.isResource = true → step (.named name args) = none)
    (buffer : ∀ t, step (.buf t) = some (.element t))
    (slots : ∀ t, step (.slots t) = some (.element t))
    (compact : ∀ t, step (.compact t) = some (.element t))
    (fields : ∀ {name args r}, records.find? (·.name == name) = some r →
        r.isResource = false → r.isHostOwned = false →
        step (.named name args) = some (.fields (r.fieldsAt args)))
    (path : ResourcePath records active t) : t.collectParams step active = none := by
  induction path with
  | resource found mandatory =>
    rw [Ty.collectParams.eq_1,resource found mandatory]
    rfl
  | buffer _ ih =>
    rw [Ty.collectParams.eq_1,buffer]
    exact ih
  | slots _ ih =>
    rw [Ty.collectParams.eq_1,slots]
    exact ih
  | compact _ ih =>
    rw [Ty.collectParams.eq_1,compact]
    exact ih
  | @field name decl active args f found ordinary visible fresh member _ ih =>
    rw [Ty.collectParams.eq_1,fields found ordinary visible]
    have refused := failed_member
      (f := fun (field : Field) => field.ty.collectParams step (.named name args :: active)) member ih
    simp [fresh, refused]

/-- Implicit disposal cannot discard an owned resource through a container or
    an instantiated field. The classifier is the one used by the checker. -/
private theorem resource_path_no_disposer (path : ResourcePath records [] t) :
    t.dropParams records = none := by
  unfold Ty.dropParams
  apply collect_resource_path _ _ _ _ _ _ path
  · intro name args r found mandatory
    simp [found,mandatory]
  · intro t; rfl
  · intro t; rfl
  · intro t; rfl
  · intro name args r found ordinary visible
    simp [found,ordinary,visible]

/-- Every finite owned route to a resource prevents implicit disposal, even if
    the route revisits the same nominal specialization. -/
theorem owned_resource_no_disposer (owned : OwnsResource records t) : t.dropParams records = none :=
  resource_path_no_disposer owned.simple

/-- An admitted disposer excludes an owned mandatory resource at any depth. -/
theorem admitted_has_no_owned_resource (admitted : ∃ deps, t.dropParams records = some deps) :
    ¬ OwnsResource records t := by
  rintro owned
  obtain ⟨deps, ok⟩ := admitted
  rw [owned_resource_no_disposer owned] at ok
  contradiction

/-- An accepted explicit drop never consumes a nested mandatory resource. -/
theorem checked_drop_no_owned_resource {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {slot : Nat}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : checkDisposal p instances = .ok ())
    (restrictions : p.callRestrictions instances false = .ok faulty) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (instruction : Analysis.instruction chosen = .step (.drop slot) yes no) :
    ¬ OwnsResource p.records proc.decl.slots[slot]!.ty :=
  admitted_has_no_owned_resource (checked_drop_slot enabled accepted restrictions declared body selected instruction)

/-- The same prohibition holds when a fault unwinds a slot retained by its caller. -/
theorem checked_unwind_no_owned_resource {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {slot : Nat}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : checkDisposal p instances = .ok ())
    (restrictions : p.callRestrictions instances false = .ok faulty) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (transferred : Analysis.transferred chosen = some passed)
    (onUnwind : slot ∈ proc.unwind[Analysis.pc chosen]!) (retained : slot ∉ passed) :
    ¬ OwnsResource p.records proc.decl.slots[slot]!.ty :=
  admitted_has_no_owned_resource
    (checked_unwind_slot enabled accepted restrictions declared body selected transferred onUnwind retained)

/-- At a checked call, the callee's disposal requirement excludes every finite
    owned path to a resource from the corresponding actual type. -/
theorem checked_call_no_owned_resource {p : Checked} {proc : CheckedProc} {sites : List Analysis.Site}
    {chosen : Analysis.Site} {faulty : CallRestrictions} {name formal : String} {t : Ty}
    (inferred : Analysis.summaries p faulty = .ok known) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (call : Analysis.instruction chosen = .step (.call name args actuals windows) yes no)
    (resolved : Analysis.bindings chosen = some binds) (bound : (formal,t) ∈ binds)
    (required : formal ∈ (known.lookup name).getD []) :
    ¬ OwnsResource p.records t := by
  obtain ⟨_,_,deps,permitted,_⟩ :=
    checked_call_argument inferred declared body selected call resolved bound required
  exact admitted_has_no_owned_resource ⟨deps,permitted⟩

end Vive.Values.Disposal
