-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Disposal.SourceAdmission

namespace Vive.Values.Disposal
open AdmissionInstances

private abbrev AliasState := MProd (List (ProcInstance × String)) (Std.HashSet String)
private def keys (state : AliasState) := (state.1.map Prod.fst).reverse

private theorem accumulated_keys (xs : List ProcInstance) (state : AliasState)
    (step : ProcInstance → AliasState → Id (ForInStep AliasState))
    (adds : ∀ i s, ∃ next, step i s = .yield next ∧
      keys next = keys s ++ (if i.types.isEmpty then [] else [i])) :
    keys (forIn xs state step : Id AliasState) = keys state ++ xs.filter (fun i => !i.types.isEmpty) := by
  induction xs generalizing state with
  | nil => simp [List.forIn_nil]
  | cons i xs ih =>
    obtain ⟨next,advance,keysNext⟩ := adds i state
    rw [List.forIn_cons,advance]
    change keys (forIn xs next step : Id AliasState) = _
    rw [ih next,keysNext]
    cases empty : i.types.isEmpty <;> simp [List.filter_cons,empty,List.append_assoc]

private theorem issued_keys (instances : List ProcInstance) (used : Std.HashSet String)
    (step : ProcInstance → AliasState → Id (ForInStep AliasState))
    (adds : ∀ i s, ∃ next, step i s = .yield next ∧
      keys next = keys s ++ (if i.types.isEmpty then [] else [i])) :
    (Id.run (do
      let r ← forIn instances ⟨[],used⟩ step
      return r.1.reverse)).map Prod.fst = instances.filter (fun i => !i.types.isEmpty) := by
  have h := accumulated_keys instances ⟨[],used⟩ step adds
  cases run : (forIn instances ⟨[],used⟩ step : Id AliasState) with
  | mk names final =>
    rw [run] at h
    simpa [run,keys,List.map_reverse,Id.run] using h

/-- The production table keeps precisely the enumerated nonempty type tuples, in order. -/
theorem nameInstances_keys (p : Checked) (instances : List ProcInstance) :
    (nameInstances p instances).map Prod.fst = instances.filter (fun i => !i.types.isEmpty) := by
  dsimp only [nameInstances]
  apply issued_keys instances (p.procs.foldl (init := ({} : Std.HashSet String)) (fun names q => names.insert q.decl.name))
  intro i state
  cases state with
  | mk names used =>
    cases empty : i.types.isEmpty with
    | true => exact ⟨⟨names,used⟩,by simp [empty],by simp [empty]⟩
    | false =>
      refine ⟨_,rfl,?_⟩
      simp [keys,empty]

private instance : LawfulBEq ProcInstance where
  rfl := by
    rintro ⟨name,types⟩
    change (name == name && types == types) = true
    simp
  eq_of_beq := by
    rintro ⟨name,types⟩ ⟨other,args⟩ equal
    change (name == other && types == args) = true at equal
    have both : name = other ∧ types = args := by simpa using equal
    simp [both.1,both.2]

private theorem lookup_of_key {rows : List (ProcInstance × String)}
    (member : i ∈ rows.map Prod.fst) : ∃ name, rows.lookup i = some name := by
  induction rows with
  | nil => simp at member
  | cons pair rows ih =>
    obtain ⟨key,name⟩ := pair
    cases equal : i == key with
    | true => exact ⟨name,by simp [List.lookup,equal]⟩
    | false =>
      have tail : i ∈ rows.map Prod.fst := by
        simp only [List.map_cons,List.mem_cons] at member
        rcases member with same | inTail
        · subst key
          simp at equal
        · exact inTail
      obtain ⟨name,hit⟩ := ih tail
      exact ⟨name,by simp [List.lookup,equal,hit]⟩

/-- Every enumerated instantiation with actual type arguments has a lookup name. -/
theorem enumerated_instance_named (member : inst ∈ instances) (typed : inst.types.isEmpty = false) :
    ∃ symbol, (nameInstances p instances).lookup inst = some symbol := by
  apply lookup_of_key
  rw [nameInstances_keys]
  exact List.mem_filter.mpr ⟨member,by simp [typed]⟩

private structure Registry (original : List String) (state : AliasState) : Prop where
  reserved : ∀ n ∈ original, n ∈ state.snd
  issued : ∀ n ∈ state.fst.map Prod.snd, n ∈ state.snd
  separated : ∀ n ∈ state.fst.map Prod.snd, n ∉ original
  unique : (state.fst.map Prod.snd).Nodup

private theorem reserved_names (procs : List CheckedProc) (used : Std.HashSet String)
    (present : sym ∈ used ∨ sym ∈ procs.map (·.decl.name)) :
    sym ∈ procs.foldl (init := used) (fun names q => names.insert q.decl.name) := by
  induction procs generalizing used with
  | nil => simpa using present
  | cons q rest ih =>
    apply ih
    rcases present with held | original
    · exact .inl (Std.HashSet.mem_insert.mpr (.inr held))
    · rcases List.mem_cons.mp original with same | tail
      · subst sym
        exact .inl Std.HashSet.mem_insert_self
      · exact .inr tail

private theorem Registry.issue (h : Registry original ⟨names,used⟩) (fresh : symbol ∉ used) :
    Registry original ⟨(inst,symbol)::names,used.insert symbol⟩ := by
  constructor
  · intro n member
    exact Std.HashSet.mem_insert.mpr (.inr (h.reserved n member))
  · intro n member
    rcases List.mem_cons.mp member with same | tail
    · subst n
      exact Std.HashSet.mem_insert_self
    · exact Std.HashSet.mem_insert.mpr (.inr (h.issued n tail))
  · intro n member
    rcases List.mem_cons.mp member with same | tail
    · subst n
      exact fun held => fresh (h.reserved symbol held)
    · exact h.separated n tail
  · exact List.nodup_cons.mpr ⟨fun held => fresh (h.issued symbol held),h.unique⟩

private theorem preserved_registry (instances : List ProcInstance) (state : AliasState)
    (step : ProcInstance → AliasState → Id (ForInStep AliasState)) (initial : Registry original state)
    (preserves : ∀ i s, Registry original s → ∃ next, step i s = .yield next ∧ Registry original next) :
    Registry original (forIn instances state step : Id AliasState) := by
  induction instances generalizing state with
  | nil => simpa [List.forIn_nil] using initial
  | cons inst rest ih =>
    obtain ⟨next,advance,valid⟩ := preserves inst state initial
    rw [List.forIn_cons,advance]
    exact ih next valid

private theorem issued_symbols (instances : List ProcInstance) (used : Std.HashSet String)
    (step : ProcInstance → AliasState → Id (ForInStep AliasState))
    (initial : Registry original ⟨[],used⟩)
    (preserves : ∀ i s, Registry original s → ∃ next, step i s = .yield next ∧ Registry original next) :
    let names := Id.run (do let state ← forIn instances ⟨[],used⟩ step; return state.fst.reverse)
    (names.map Prod.snd).Nodup ∧ ∀ n ∈ names.map Prod.snd, n ∉ original := by
  have valid := preserved_registry instances ⟨[],used⟩ step initial preserves
  cases run : (forIn instances ⟨[],used⟩ step : Id AliasState) with
  | mk names final =>
    rw [run] at valid
    have reversed : (names.map Prod.snd).reverse.Nodup := by
      simpa [List.Nodup,List.pairwise_reverse,ne_comm] using valid.unique
    simpa [run,Id.run,List.map_reverse] using And.intro reversed valid.separated

/-- Issued names are distinct and cannot shadow an original checked procedure. -/
theorem nameInstances_symbols (p : Checked) (instances : List ProcInstance) :
    ((nameInstances p instances).map Prod.snd).Nodup ∧
      ∀ n ∈ (nameInstances p instances).map Prod.snd, n ∉ p.procs.map (·.decl.name) := by
  dsimp only [nameInstances]
  apply issued_symbols instances (p.procs.foldl (init := ({} : Std.HashSet String)) (fun names q => names.insert q.decl.name))
  · exact ⟨fun n mem => reserved_names p.procs {} (.inr mem),by simp,by simp,by simp⟩
  · intro inst state valid
    cases state with
    | mk names used =>
      cases empty : inst.types.isEmpty with
      | true => exact ⟨⟨names,used⟩,by simp [empty],valid⟩
      | false =>
        refine ⟨_,rfl,valid.issue ?_⟩
        exact freshName_unused used _

private theorem view_symbol (built : view methods named bodies (inst,symbol) = .ok pair) :
    pair.1.decl.name = symbol := by
  cases found : bodies.find? (fun row => row.1.decl.name == inst.name) with
  | none => simp [view,found] at built
  | some body =>
    obtain ⟨proc,original⟩ := body
    have eq : (instantiate methods named proc inst symbol,original) = pair := by
      simpa [view,found,pure,Except.pure] using built
    cases eq
    rfl

private theorem view_names {entries : List (ProcInstance × String)}
    (built : entries.mapM (view methods named bodies) = .ok rows) :
    rows.map (fun pair => pair.1.decl.name) = entries.map Prod.snd := by
  induction entries generalizing rows with
  | nil =>
    have eq : [] = rows := Except.ok.inj built
    simp [← eq]
  | cons entry entries ih =>
    cases first : view methods named bodies entry with
    | error message => simp [List.mapM_cons,first,Bind.bind,Except.bind] at built
    | ok pair =>
      cases rest : entries.mapM (view methods named bodies) with
      | error message => simp [List.mapM_cons,first,rest,Bind.bind,Except.bind] at built
      | ok tail =>
        have eq : pair::tail = rows := by
          simpa [List.mapM_cons,first,rest,Bind.bind,Except.bind,pure,Except.pure] using built
        cases eq
        cases entry with
        | mk inst symbol => simp [view_symbol first,ih rest]

private theorem find_unique_name {entries : List CheckedProc}
    (unique : (entries.map (·.decl.name)).Nodup) (member : proc ∈ entries) :
    entries.find? (fun q => q.decl.name == proc.decl.name) = some proc := by
  induction entries with
  | nil => simp at member
  | cons other rest ih =>
    have names := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | tail
    · subst other
      simp
    · have diff : other.decl.name ≠ proc.decl.name := by
        intro equal
        apply names.1
        exact List.mem_map.mpr ⟨_,tail,equal.symm⟩
      simpa [List.find?_cons,diff] using ih names.2 tail

/-- A rewritten call finds its actual specialized body by name in the safety
    graph. No distinct-name hypothesis is required from the caller. -/
theorem prepared_alias_lookup {p safe : Checked} {sources origins : List Proc}
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (requested : (inst,symbol) ∈ nameInstances p instances)
    (source : (p.procs.zip sources).find? (fun pair => pair.1.decl.name == inst.name) = some (proc,original)) :
    safe.findProc? symbol = some (instantiate p.methods (nameInstances p instances) proc inst symbol) := by
  obtain ⟨unique,separated⟩ := nameInstances_symbols p instances
  have outside := separated symbol (List.mem_map.mpr ⟨_,requested,rfl⟩)
  have inhabited : (nameInstances p instances).isEmpty = false := by
    cases list : nameInstances p instances with
    | nil => simp [list] at requested
    | cons _ _ => rfl
  cases built : (nameInstances p instances).mapM (view p.methods (nameInstances p instances) (p.procs.zip sources)) with
  | error msg => simp [prepare,inhabited,built,Bind.bind,Except.bind,pure,Except.pure] at prepared
  | ok rows =>
    simp only [prepare,inhabited,Bool.false_eq_true,if_false,built,Bind.bind,Except.bind,pure,Except.pure,
      Except.ok.injEq,Prod.mk.injEq] at prepared
    obtain ⟨same,_,_⟩ := prepared
    subst safe
    obtain ⟨pair,member,ok⟩ := mapped_member built requested
    have equals : (instantiate p.methods (nameInstances p instances) proc inst symbol,original) = pair := by
      simpa [view,source,pure,Except.pure] using ok
    subst pair
    let copy := instantiate p.methods (nameInstances p instances) proc inst symbol
    have present : copy ∈ rows.unzip.1 := by
      rw [List.unzip_fst]
      exact List.mem_map.mpr ⟨_,member,rfl⟩
    have names : rows.unzip.1.map (·.decl.name) = (nameInstances p instances).map Prod.snd := by
      rw [List.unzip_fst,List.map_map]
      exact view_names built
    have hit := find_unique_name (names ▸ unique) present
    have absent : p.procs.find? (fun q => q.decl.name == symbol) = none := by
      apply List.find?_eq_none.mpr
      intro q mem same
      have eq : q.decl.name = symbol := by simpa using same
      exact outside (List.mem_map.mpr ⟨q,mem,eq⟩)
    rw [Checked.findProc?_eq]
    change ((p.procs.map _ ++ rows.unzip.1).find? (fun q => q.decl.name == symbol)) = some copy
    rw [List.find?_append,List.find?_map]
    change ((p.procs.find? (fun q => q.decl.name == symbol)).map _).or _ = some copy
    simpa [absent,copy,instantiate] using hit

/-- An enumerated default resolves to the actual checked body even when an authored
    or generated name has the same spelling. Slot types follow its invocation. -/
theorem prepared_enumerated_default {p safe : Checked} {sources origins : List Proc}
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (row : p.methods.lookup callee = some implementations) (defaultBody : implementations.hasDefault = true)
    (miss : implementations.targets.lookup (actualTypes bindings types) = none)
    (member : ProcInstance.ofCall callee types bindings ∈ instances)
    (typed : (ProcInstance.ofCall callee types bindings).types.isEmpty = false)
    (source : (p.procs.zip sources).find? (fun pair => pair.1.decl.name == callee) = some (proc,original)) :
    ∃ (symbol : String) (copy : CheckedProc), (nameInstances p instances).lookup (ProcInstance.ofCall callee types bindings) = some symbol ∧
      p.selectMethod (ProcInstance.ofCall callee types bindings) = .ok (ProcInstance.ofCall callee types bindings) ∧
      calls p.methods (nameInstances p instances) bindings (.step (.call callee types args windows) yes no) =
        .step (.call symbol [] args windows) yes no ∧ safe.findProc? symbol = some copy ∧
      copy.unwind = proc.unwind ∧ safe.records = p.records ∧
      ∀ {i : Nat} {slot : Slot}, proc.decl.slots[i]? = some slot → (copy.decl.slots[i]?).map (·.ty) =
        some (slot.ty.subst (proc.decl.params.zip (ProcInstance.ofCall callee types bindings).types)) := by
  obtain ⟨symbol,alias⟩ := enumerated_instance_named (p := p) member typed
  have tuple : ProcInstance.ofCall callee types bindings = ⟨callee,actualTypes bindings types⟩ := by
    rw [actual_call_types callee]
    rfl
  obtain ⟨selected,rewrite⟩ := default_call (args := args) (windows := windows) (yes := yes) (no := no)
    row defaultBody miss (tuple ▸ alias)
  have covered : (ProcInstance.ofCall callee types bindings,symbol) ∈ nameInstances p instances := by
    obtain ⟨before,after,joined,_⟩ := List.lookup_eq_some_iff.mp alias
    rw [joined]
    simp
  obtain ⟨_,records⟩ := prepared_instance prepared covered source
  have actual := prepared_alias_lookup prepared covered source
  refine ⟨symbol,_,alias,tuple ▸ selected,rewrite,actual,rfl,records,?_⟩
  intro i slot found
  exact instantiate_slot found

/-- A concrete slot of the resolved default cannot silently own a resource at a
    selected disposal site of the ordinary source checker’s safety image. -/
theorem resolved_default_disposal {p safe : Checked} {i : Nat} {slot : Slot} (image : SafetyImage p safe visits)
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (row : p.methods.lookup callee = some implementations) (defaultBody : implementations.hasDefault = true)
    (miss : implementations.targets.lookup (actualTypes bindings types) = none)
    (member : ProcInstance.ofCall callee types bindings ∈ instances)
    (typed : (ProcInstance.ofCall callee types bindings).types.isEmpty = false)
    (source : (p.procs.zip sources).find? (fun pair => pair.1.decl.name == callee) = some (proc,original))
    (atSlot : proc.decl.slots[i]? = some slot) :
    ∃ (symbol : String) (copy : CheckedProc),
      p.selectMethod (ProcInstance.ofCall callee types bindings) = .ok (ProcInstance.ofCall callee types bindings) ∧
      calls p.methods (nameInstances p instances) bindings (.step (.call callee types args windows) yes no) =
        .step (.call symbol [] args windows) yes no ∧ safe.findProc? symbol = some copy ∧
      ∀ {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site},
        safe.callRestrictions visits false = .ok faulty →
        copy.filterMapReachable (Analysis.select safe faulty) = .ok sites → chosen ∈ sites →
        copy.decl.slots[i]!.ty ∈ Analysis.localTypes copy chosen →
        ¬ OwnsResource p.records (slot.ty.subst (proc.decl.params.zip (ProcInstance.ofCall callee types bindings).types)) := by
  obtain ⟨symbol,copy,_,dispatch,rewrite,found,_,records,fields⟩ := prepared_enumerated_default
    (args := args) (windows := windows) (yes := yes) (no := no) prepared row defaultBody miss member typed source
  refine ⟨symbol,copy,dispatch,rewrite,found,?_⟩
  intro faulty sites chosen restrictions scan selected obligation
  have present : copy ∈ safe.procs := List.mem_of_find?_eq_some (by simpa using found)
  have excluded := image.local_no_owned_resource restrictions present scan selected obligation
  have eq := fields atSlot
  cases located : copy.decl.slots[i]? with
  | none => simp [located] at eq
  | some actual =>
    rw [located] at eq
    have exactType : actual.ty = slot.ty.subst (proc.decl.params.zip (ProcInstance.ofCall callee types bindings).types) :=
      Option.some.inj eq
    rwa [records,List.getElem!_of_getElem? located,exactType] at excluded

end Vive.Values.Disposal
