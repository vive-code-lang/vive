import Vive.Values.Disposal.Unwind

namespace Vive.Values.Disposal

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

/-- A finite ownership path to an open type parameter, following the same fields and
    storage constructors as `OwnsResource`. -/
inductive OwnsParam (records : List Record) (name : String) : Ty → Prop where
  | here : OwnsParam records name (.var name)
  | next : OwnedEdge records t child → OwnsParam records name child → OwnsParam records name t

private inductive ResourceHere (records : List Record) : Ty → Prop where
  | atRecord (found : records.find? (·.name == name) = some decl)
      (mandatory : decl.isResource = true) : ResourceHere records (.named name args)

/-- A finite ownership path to a chosen terminal. Record fields use their actual
    type arguments. Each nominal specialization appears at most once on the path.
    Borrowed views and opaque host-owned records have no traversable fields. -/
private inductive SimplePath (records : List Record) (atEnd : Ty → Prop) : List Ty → Ty → Prop where
  | stop : atEnd t → SimplePath records atEnd active t
  | buffer : SimplePath records atEnd active t → SimplePath records atEnd active (.buf t)
  | slots : SimplePath records atEnd active t → SimplePath records atEnd active (.slots t)
  | compact : SimplePath records atEnd active t → SimplePath records atEnd active (.compact t)
  | field (found : records.find? (·.name == name) = some decl)
      (ordinary : decl.isResource = false) (visible : decl.isHostOwned = false)
      (fresh : .named name args ∉ active) (member : f ∈ decl.fieldsAt args)
      (child : SimplePath records atEnd (.named name args :: active) f.ty) :
      SimplePath records atEnd active (.named name args)

private theorem SimplePath.restrict (path : SimplePath records atEnd active t)
    (within : ∀ x ∈ smaller, x ∈ active) : SimplePath records atEnd smaller t := by
  induction path generalizing smaller with
  | stop here => exact .stop here
  | buffer _ ih => exact .buffer (ih within)
  | slots _ ih => exact .slots (ih within)
  | compact _ ih => exact .compact (ih within)
  | field found ordinary visible fresh member _ ih =>
    apply SimplePath.field found ordinary visible (fun present => fresh (within _ present)) member
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (within x rest)

/-- Insert an ancestor into an existing simple path. Encountering that ancestor
    again gives a direct suffix back to the resource, so the cycle can be erased. -/
private theorem SimplePath.insertAncestor (path : SimplePath records atEnd active t)
    (split : active = before ++ after) (ancestor : Ty) :
    SimplePath records atEnd (before ++ ancestor :: after) t ∨ SimplePath records atEnd after ancestor := by
  induction path generalizing before after with
  | stop here => exact .inl (.stop here)
  | buffer _ ih => exact (ih split).imp SimplePath.buffer id
  | slots _ ih => exact (ih split).imp SimplePath.slots id
  | compact _ ih => exact (ih split).imp SimplePath.compact id
  | @field name decl active args f found ordinary visible fresh member child ih =>
    subst active
    by_cases same : Ty.named name args = ancestor
    · subst ancestor
      right
      apply (SimplePath.field found ordinary visible fresh member child).restrict
      exact fun x hx => List.mem_append.mpr (.inr hx)
    · rcases ih (before := .named name args :: before) (after := after) rfl with rest | cycle
      · left
        apply SimplePath.field found ordinary visible _ member rest
        simpa [List.mem_append, same] using fresh
      · exact .inr cycle

private theorem OwnedEdge.prepend (edge : OwnedEdge records t child)
    (suffix : SimplePath records atEnd [] child) : SimplePath records atEnd [] t := by
  cases edge with
  | buffer => exact .buffer suffix
  | slots => exact .slots suffix
  | compact => exact .compact suffix
  | @field name decl args f found ordinary visible member =>
    rcases suffix.insertAncestor (before := []) (after := []) rfl (.named name args) with child | cycle
    · exact .field found ordinary visible (by simp) member child
    · exact cycle

private theorem OwnsResource.simple (owned : OwnsResource records t) :
    SimplePath records (ResourceHere records) [] t := by
  induction owned with
  | here found mandatory => exact .stop (.atRecord found mandatory)
  | next edge _ ih => exact edge.prepend ih

private theorem OwnsParam.simple (path : OwnsParam records n t) :
    SimplePath records (· = .var n) [] t := by
  induction path with
  | here => exact .stop rfl
  | next edge _ ih => exact edge.prepend ih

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
    (path : SimplePath records (ResourceHere records) active t) : t.collectParams step active = none := by
  induction path with
  | stop here =>
    obtain ⟨found,mandatory⟩ := here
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
private theorem resource_path_no_disposer (path : SimplePath records (ResourceHere records) [] t) :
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

private theorem mapped_value {f : α → Option β} {xs : List α} {ys : List β}
    (member : x ∈ xs) (returned : xs.mapM f = some ys) : ∃ b ∈ ys, f x = some b := by
  induction xs generalizing ys with
  | nil => cases member
  | cons a rest ih =>
    rw [List.mapM_cons] at returned
    cases head : f a with
    | none => simp [head] at returned
    | some b =>
      cases tail : rest.mapM f with
      | none => simp [head,tail] at returned
      | some bs =>
        have same : b :: bs = ys := by simpa [head,tail] using returned
        subst ys
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨b,List.mem_cons_self,head⟩
        · obtain ⟨v,seen,found⟩ := ih later tail
          exact ⟨v,List.mem_cons_of_mem _ seen,found⟩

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

private theorem collect_parameter (step : Ty → Option ParamStep)
    (paramCase : ∀ name, step (.var name) = some (.done [name]))
    (buffer : ∀ t, step (.buf t) = some (.element t))
    (slots : ∀ t, step (.slots t) = some (.element t))
    (compact : ∀ t, step (.compact t) = some (.element t))
    (fields : ∀ {name args r}, records.find? (·.name == name) = some r →
        r.isResource = false → r.isHostOwned = false →
        step (.named name args) = some (.fields (r.fieldsAt args)))
    (path : SimplePath records (· = .var n) active t) :
    ∀ deps, t.collectParams step active = some deps → n ∈ deps := by
  induction path with
  | stop same =>
    subst_vars
    intro deps ok
    rw [Ty.collectParams.eq_1,paramCase] at ok
    have eq : [n] = deps := Option.some.inj ok
    simp [← eq]
  | buffer _ ih =>
    rwa [Ty.collectParams.eq_1,buffer]
  | slots _ ih =>
    rwa [Ty.collectParams.eq_1,slots]
  | compact _ ih =>
    rwa [Ty.collectParams.eq_1,compact]
  | @field name decl active args field found ordinary visible fresh member _ ih =>
    intro deps ok
    rw [Ty.collectParams.eq_1,fields found ordinary visible] at ok
    let classify := fun (f : Field) => f.ty.collectParams step (.named name args :: active)
    cases scanned : (decl.fieldsAt args).mapM classify with
    | none =>
      dsimp [classify] at scanned
      simp [fresh,scanned] at ok
    | some rows =>
      obtain ⟨one,seen,atField⟩ := mapped_value member scanned
      dsimp [classify] at scanned
      have same : rows.flatten.eraseDups = deps := by simpa [fresh,scanned] using ok
      rw [← same,List.eraseDups]
      apply keep_name _ _ (.inl (List.mem_flatten_of_mem seen (ih one atField)))

/-- A variable reached through owned fields or container elements contributes
    its name to every successful disposal summary of the containing type. -/
theorem owned_parameter_in_summary (path : OwnsParam records n t)
    (admitted : t.dropParams records = some deps) : n ∈ deps := by
  unfold Ty.dropParams at admitted
  exact collect_parameter _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun found ordinary visible => by simp [found,ordinary,visible]) path.simple deps admitted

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
