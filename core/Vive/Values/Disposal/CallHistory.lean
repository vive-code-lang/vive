-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Disposal.Specialization

namespace Vive.Values.Disposal

/-- Finite paths of ordinary calls from a monomorphic entry. Every edge names
    a reachable checked instruction, its recovered bindings and the actual
    instance selected by the compiled procedure graph. -/
inductive CallHistory (p : Checked) (faulty : CallRestrictions) : CheckedProc → List Ty → Prop where
  | entry (found : p.findProc? proc.decl.name = some proc) (closed : proc.decl.params = []) :
      CallHistory p faulty proc []
  | call (previous : CallHistory p faulty caller outer)
      (found : p.findProc? callee.decl.name = some callee)
      (scan : caller.filterMapReachable (Analysis.select p faulty) = .ok sites)
      (member : chosen ∈ sites)
      (instruction : Analysis.instruction chosen = .step (.call callee.decl.name args places windows) yes no)
      (bindings : Analysis.bindings chosen = some (callee.decl.params.zip args))
      (dispatch : p.selectMethod (ProcInstance.ofCall callee.decl.name args (caller.decl.params.zip outer)) =
        .ok (ProcInstance.ofCall callee.decl.name args (caller.decl.params.zip outer))) :
      CallHistory p faulty callee (ProcInstance.ofCall callee.decl.name args (caller.decl.params.zip outer)).types

private theorem CallHistory.declared (path : CallHistory p faulty proc outer) : proc ∈ p.procs := by
  cases path with
  | entry found _ => exact List.mem_of_find?_eq_some (by simpa using found)
  | call _ found _ _ _ _ _ => exact List.mem_of_find?_eq_some (by simpa using found)

private theorem bind_ok {action : Result α} {f : α → Result β} {value : β}
    (ok : (action >>= f) = .ok value) : ∃ x, action = .ok x ∧ f x = .ok value := by
  cases action with
  | error msg => cases ok
  | ok x => exact ⟨x,rfl,ok⟩

private theorem map_names {action : α → Result β} {xs : List α} {ys : List β}
    {source : α → String} {target : β → String}
    (mapped : xs.mapM action = .ok ys)
    (preserved : ∀ x y, action x = .ok y → target y = source x) :
    ys.map target = xs.map source := by
  induction xs generalizing ys with
  | nil =>
    have eq : [] = ys := Except.ok.inj mapped
    simp [← eq]
  | cons x xs ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨y,got,tail⟩ := bind_ok mapped
    obtain ⟨rest,scanned,returned⟩ := bind_ok tail
    have eq : y :: rest = ys := Except.ok.inj returned
    simp only [← eq,List.map_cons,preserved x y got,ih scanned]

/-- Inference returns exactly one row per procedure, in declaration order. -/
theorem summary_names (inferred : Analysis.summaries p faulty = .ok known) :
    known.map Prod.fst = p.procs.map (·.decl.name) := by
  obtain ⟨bodies,prepared,solved⟩ := bind_ok inferred
  have fixed := close_fixed solved
  have sources : bodies.map (fun pair => pair.1.decl.name) = p.procs.map (·.decl.name) := by
    apply map_names prepared
    intro proc pair atProc
    obtain ⟨_,_,returned⟩ := bind_ok atProc
    obtain rfl := Except.ok.inj returned
    rfl
  refine Eq.trans (?_ : known.map Prod.fst = bodies.map (fun pair => pair.1.decl.name)) sources
  apply map_names fixed
  rintro ⟨proc,sites⟩ row atProc
  obtain ⟨_,_,returned⟩ := bind_ok atProc
  obtain rfl := Except.ok.inj returned
  rfl

private theorem lookup_row {rows : Requirements} (unique : (rows.map Prod.fst).Nodup)
    (row : (name,need) ∈ rows) : rows.lookup name = some need := by
  induction rows with
  | nil => cases row
  | cons head rest ih =>
    obtain ⟨key,value⟩ := head
    obtain ⟨fresh,later⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp row with same | tail
    · cases same; simp [List.lookup]
    · have diff : name ≠ key := by
        intro same
        subst key
        exact fresh (List.mem_map.mpr ⟨(name,need),tail,rfl⟩)
      have absent : (name == key) = false := beq_eq_false_iff_ne.mpr diff
      simpa [List.lookup,absent] using ih later tail

private theorem source_binding {params : List String} {args : List Ty} {env : List (String × Ty)}
    (selected : (params.zip (args.map (·.subst env))).lookup formal = some value) :
    ∃ t, (formal,t) ∈ params.zip args ∧ t.subst env = value := by
  induction params generalizing args with
  | nil => simp [List.zip,List.lookup] at selected
  | cons n ns ih =>
    cases args with
    | nil => simp [List.zip,List.lookup] at selected
    | cons x xs =>
      by_cases eq : formal = n
      · subst formal
        exact ⟨x,by simp [List.zip],by simpa [List.zip,List.lookup] using selected⟩
      · have miss : (formal == n) = false := beq_eq_false_iff_ne.mpr eq
        obtain ⟨t,mapped,same⟩ := ih (args := xs) (by simpa [List.zip,List.lookup,miss] using selected)
        exact ⟨t,List.mem_cons_of_mem _ mapped,same⟩

/-- Starting at a monomorphic entry discharges the caller premise at every
    depth. A retained phantom argument is unrestricted. The procedure table
    has distinct scoped names, as in the source checker. -/
theorem history_required_argument (inferred : Analysis.summaries p faulty = .ok known)
    (names : (p.procs.map (·.decl.name)).Nodup) (history : CallHistory p faulty proc outer) :
    ∀ n ∈ (known.lookup proc.decl.name).getD [], ∀ value,
      (proc.decl.params.zip outer).lookup n = some value → ¬ OwnsResource p.records value := by
  have unique : (known.map Prod.fst).Nodup := by simpa only [summary_names inferred] using names
  induction history with
  | entry found closed =>
    intro _ _ _ present
    simp [closed,List.zip,List.lookup] at present
  | @call caller argsOuter callee sites chosen args places windows yes no path found scan member ins bindings dispatch ih =>
    intro n required value selected
    obtain ⟨t,membership,same⟩ := source_binding selected
    subst value
    obtain ⟨row,present,safe⟩ :=
      checked_call_specialization inferred path.declared scan member ins bindings membership required argsOuter
    apply safe
    simpa [lookup_row unique present] using ih

/-- A local disposal site reached from an ordinary monomorphic entry cannot
    silently discard a resource after the complete chain of substitutions. -/
theorem history_local_no_owned_resource (inferred : Analysis.summaries p faulty = .ok known)
    (names : (p.procs.map (·.decl.name)).Nodup) (history : CallHistory p faulty proc outer)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (wanted : t ∈ Analysis.localTypes proc chosen) :
    ¬ OwnsResource p.records (t.subst (proc.decl.params.zip outer)) := by
  obtain ⟨row,present,safe⟩ :=
    checked_local_specialization inferred history.declared body selected wanted outer
  have unique : (known.map Prod.fst).Nodup := by simpa only [summary_names inferred] using names
  apply safe
  simpa [lookup_row unique present] using history_required_argument inferred names history

/-- Resource exclusion for an instantiated explicit drop at any ordinary call depth. -/
theorem history_drop_no_owned_resource (inferred : Analysis.summaries p faulty = .ok known)
    (names : (p.procs.map (·.decl.name)).Nodup) (history : CallHistory p faulty proc outer)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (instruction : Analysis.instruction chosen = .step (.drop slot) yes no) :
    ¬ OwnsResource p.records (proc.decl.slots[slot]!.ty.subst (proc.decl.params.zip outer)) :=
  history_local_no_owned_resource inferred names history body selected (drop_in_local_types instruction)

/-- Resource exclusion for a retained caller slot on this instantiated fault path. -/
theorem history_unwind_no_owned_resource (inferred : Analysis.summaries p faulty = .ok known)
    (names : (p.procs.map (·.decl.name)).Nodup) (history : CallHistory p faulty proc outer)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (transfer : Analysis.transferred chosen = some passed)
    (unwind : slot ∈ proc.unwind[Analysis.pc chosen]!) (retained : slot ∉ passed) :
    ¬ OwnsResource p.records (proc.decl.slots[slot]!.ty.subst (proc.decl.params.zip outer)) :=
  history_local_no_owned_resource inferred names history body selected (retained_in_local_types transfer unwind retained)

/-- The successful production check supplies the table used by the path proof. -/
theorem accepted_history_local_no_owned_resource
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : checkDisposal p instances = .ok ())
    (restrictions : p.callRestrictions instances false = .ok faulty)
    (names : (p.procs.map (·.decl.name)).Nodup) (history : CallHistory p faulty proc outer)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (wanted : t ∈ Analysis.localTypes proc chosen) :
    ¬ OwnsResource p.records (t.subst (proc.decl.params.zip outer)) := by
  obtain ⟨known,inferred⟩ := checked_summaries enabled accepted restrictions
  exact history_local_no_owned_resource inferred names history body selected wanted

end Vive.Values.Disposal
