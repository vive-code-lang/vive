-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Disposal.SourceAdmission
import Vive.Core.Result.Lists
import Vive.Core.Check.Names

namespace Vive.Core.Disposal
open AdmissionInstances

private abbrev AliasState := MProd (List (ProcInstance × String)) (Std.HashSet String)
private def keys (state : AliasState) := (state.1.map Prod.fst).reverse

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
  · exact fun n mem => Std.HashSet.mem_insert.mpr (.inr (h.reserved n mem))
  · simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨Std.HashSet.mem_insert_self,fun n mem => Std.HashSet.mem_insert.mpr (.inr (h.issued n mem))⟩
  · simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨fun held => fresh (h.reserved symbol held),h.separated⟩
  · exact List.nodup_cons.mpr ⟨fun held => fresh (h.issued symbol held),h.unique⟩

/-- The naming loop preserves the registry while issuing one symbol for each typed key. -/
private theorem issued (xs : List ProcInstance) (state : AliasState)
    (step : ProcInstance → AliasState → Id (ForInStep AliasState))
    (valid : Registry original state)
    (adds : ∀ i s, Registry original s → ∃ next, step i s = .yield next ∧ Registry original next ∧
      keys next = keys s ++ (if i.types.isEmpty then [] else [i])) :
    let names := Id.run (do let r ← forIn xs state step; return r.fst.reverse)
    names.map Prod.fst = keys state ++ xs.filter (fun i => !i.types.isEmpty) ∧
      (names.map Prod.snd).Nodup ∧ ∀ n ∈ names.map Prod.snd, n ∉ original := by
  induction xs generalizing state with
  | nil =>
    simpa [List.forIn_nil,Id.run,keys,List.map_reverse,List.Nodup,List.pairwise_reverse,ne_comm] using
      And.intro valid.unique valid.separated
  | cons i xs ih =>
    obtain ⟨next,advance,held,more⟩ := adds i state valid
    rw [List.forIn_cons,advance]
    have tail := ih next held
    rw [more] at tail
    cases empty : i.types.isEmpty <;> simpa [List.filter_cons,empty,List.append_assoc] using tail

private theorem naming (p : Checked) (instances : List ProcInstance) :
    let names := nameInstances p instances
    names.map Prod.fst = instances.filter (fun i => !i.types.isEmpty) ∧
      (names.map Prod.snd).Nodup ∧ ∀ n ∈ names.map Prod.snd, n ∉ p.procs.map (·.decl.name) := by
  dsimp only [nameInstances]
  apply issued instances ⟨[],p.procs.foldl (init := ({} : Std.HashSet String)) (fun names q => names.insert q.decl.name)⟩
  · exact ⟨fun _ mem => reserved_names p.procs {} (.inr mem), by simp, by simp, by simp⟩
  · rintro i ⟨names,used⟩ valid
    cases empty : i.types.isEmpty with
    | true => exact ⟨⟨names,used⟩,by simp [empty],valid,by simp [empty]⟩
    | false => exact ⟨_,rfl,valid.issue (freshName_unused used _),by simp [keys,empty]⟩

/-- The production table keeps precisely the enumerated nonempty type tuples, in order. -/
theorem nameInstances_keys (p : Checked) (instances : List ProcInstance) :
    (nameInstances p instances).map Prod.fst = instances.filter (fun i => !i.types.isEmpty) :=
  (naming p instances).1

/-- Issued names are distinct and cannot shadow an original checked procedure. -/
theorem nameInstances_symbols (p : Checked) (instances : List ProcInstance) :
    ((nameInstances p instances).map Prod.snd).Nodup ∧
      ∀ n ∈ (nameInstances p instances).map Prod.snd, n ∉ p.procs.map (·.decl.name) :=
  (naming p instances).2

/-- Every enumerated instantiation with actual type arguments has a lookup name. -/
theorem enumerated_instance_named (member : inst ∈ instances) (typed : inst.types.isEmpty = false) :
    ∃ symbol, (nameInstances p instances).lookup inst = some symbol := by
  have issued : inst ∈ (nameInstances p instances).map Prod.fst := by simp [nameInstances_keys,member,typed]
  obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp issued
  apply Option.ne_none_iff_exists'.mp
  intro miss
  simpa using List.lookup_eq_none_iff.mp miss entry mem

private theorem view_symbol (built : view dispatch bodies (inst,symbol) = .ok pair) :
    pair.1.decl.name = symbol := by
  cases found : bodies.get inst.name with
  | none => simp [view,found] at built
  | some body =>
    obtain ⟨proc,original⟩ := body
    have eq : (instantiate dispatch proc inst symbol,original) = pair := by
      simpa [view,found,pure,Except.pure] using built
    cases eq
    rfl

theorem view_names {entries : List (ProcInstance × String)}
    (built : entries.mapM (view dispatch bodies) = .ok rows) :
    rows.map (fun pair => pair.1.decl.name) = entries.map Prod.snd := by
  apply List.ext_getElem (by simp [Result.mapM_length built])
  intro i hi hj
  simp only [List.length_map] at hi hj
  obtain ⟨pair,at_,cell⟩ := Result.mapM_target built (List.getElem?_eq_getElem hj)
  have hit := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans at_)
  simpa [hit] using view_symbol (inst := entries[i].1) (symbol := entries[i].2) cell

/-- A rewritten call finds its actual specialized body by name in the safety
    graph. No distinct-name hypothesis is required from the caller. -/
theorem prepared_alias_lookup {p safe : Checked} {sources origins : List Proc}
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (requested : (inst,symbol) ∈ nameInstances p instances)
    (source : (p.procs.zip sources).find? (fun pair => pair.1.decl.name == inst.name) = some (proc,original)) :
    safe.findProc? symbol = some (instantiate (dispatchFor p (nameInstances p instances)) proc inst symbol) := by
  obtain ⟨unique,separated⟩ := nameInstances_symbols p instances
  have outside := separated symbol (List.mem_map.mpr ⟨_,requested,rfl⟩)
  have nonempty : (nameInstances p instances).isEmpty = false := by simp [List.ne_nil_of_mem requested]
  simp only [prepare,nonempty,Bool.false_and,Bool.false_eq_true,if_false,pure_bind] at prepared
  obtain ⟨rows,built,done⟩ := Result.bind_ok prepared
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj done)
  obtain ⟨pair,member,ok⟩ := Result.mapM_keeps built requested
  have equals : (instantiate (dispatchFor p (nameInstances p instances)) proc inst symbol,original) = pair := by
    simpa [view,bodyIndex,Analysis.NameIndex.first,source,pure,Except.pure] using ok
  subst pair
  let copy := instantiate (dispatchFor p (nameInstances p instances)) proc inst symbol
  have present : copy ∈ rows.unzip.1 := by
    rw [List.unzip_fst]
    exact List.mem_map.mpr ⟨_,member,rfl⟩
  have names : rows.unzip.1.map (·.decl.name) = (nameInstances p instances).map Prod.snd := by
    rw [List.unzip_fst,List.map_map]
    exact view_names built
  have hit := findDecl?_named (name := fun q => q.decl.name) (names ▸ unique) present
  rw [findDecl?_eq] at hit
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
    (miss : implementations.targets.lookup (TypeBindings.substTuple types bindings) = none)
    (member : ProcInstance.ofCall callee types bindings ∈ instances)
    (typed : (ProcInstance.ofCall callee types bindings).types.isEmpty = false)
    (source : (p.procs.zip sources).find? (fun pair => pair.1.decl.name == callee) = some (proc,original)) :
    ∃ (symbol : String) (copy : CheckedProc), (nameInstances p instances).lookup (ProcInstance.ofCall callee types bindings) = some symbol ∧
      p.selectMethod (ProcInstance.ofCall callee types bindings) = .ok (ProcInstance.ofCall callee types bindings) ∧
      calls p.methods (Aliases.index (nameInstances p instances)) bindings (.step (.call callee types args windows) yes no) =
        .step (.call symbol (freeTypes (TypeBindings.substTuple types bindings)) args windows) yes no ∧ safe.findProc? symbol = some copy ∧
      copy.unwind = proc.unwind ∧ safe.records = p.records ∧
      ∀ {i : Nat} {slot : Slot}, proc.decl.slots[i]? = some slot → (copy.decl.slots[i]?).map (·.ty) =
        some (slot.ty.subst (proc.decl.params.zip (ProcInstance.ofCall callee types bindings).types)) := by
  obtain ⟨symbol,alias⟩ := enumerated_instance_named (p := p) member typed
  obtain ⟨selected,rewrite⟩ := default_call (named := Aliases.index (nameInstances p instances))
    (args := args) (windows := windows) (yes := yes) (no := no) row defaultBody miss (Aliases.index_exact alias)
  have covered := alias_member alias
  obtain ⟨_,records⟩ := prepared_instance prepared covered source
  have actual := prepared_alias_lookup prepared covered source
  refine ⟨symbol,_,alias,checked_default_dispatch selected,rewrite,actual,rfl,records,?_⟩
  intro i slot found
  exact instantiate_slot found

/-- A concrete slot of the resolved default cannot silently own a resource at a
    selected disposal site of the ordinary source checker’s safety image. -/
theorem resolved_default_disposal {p safe : Checked} {i : Nat} {slot : Slot} (image : SafetyImage p safe visits)
    (prepared : prepare p instances sources = .ok (safe,visits,origins))
    (row : p.methods.lookup callee = some implementations) (defaultBody : implementations.hasDefault = true)
    (miss : implementations.targets.lookup (TypeBindings.substTuple types bindings) = none)
    (member : ProcInstance.ofCall callee types bindings ∈ instances)
    (typed : (ProcInstance.ofCall callee types bindings).types.isEmpty = false)
    (source : (p.procs.zip sources).find? (fun pair => pair.1.decl.name == callee) = some (proc,original))
    (atSlot : proc.decl.slots[i]? = some slot) :
    ∃ (symbol : String) (copy : CheckedProc),
      p.selectMethod (ProcInstance.ofCall callee types bindings) = .ok (ProcInstance.ofCall callee types bindings) ∧
      calls p.methods (Aliases.index (nameInstances p instances)) bindings (.step (.call callee types args windows) yes no) =
        .step (.call symbol (freeTypes (TypeBindings.substTuple types bindings)) args windows) yes no ∧ safe.findProc? symbol = some copy ∧
      ∀ {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site},
        safe.callRestrictions visits .noFault = .ok faulty →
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

end Vive.Core.Disposal
