-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural
import Vive.Core.Disposal
import Vive.Core.Requirements.Inference
import Vive.Core.Result.Lists

/-! Implicit disposal at a recorded drop or caller unwind site. The full proof target imports
this module separately from the native compiler. -/

namespace Vive.Core.Disposal

abbrev Rows := List (String × List String)

namespace Analysis

abbrev Site := Requirements.Site
abbrev pc := Requirements.Site.pc
abbrev instruction := Requirements.Site.instruction
abbrev transferred := Requirements.Site.transferred
abbrev bindings := Requirements.Site.bindings
abbrev select (p : Checked) := Requirements.select p.proceduresByName
abbrev localTypes := Requirements.Site.disposals
abbrev context (p : Checked) (faulty : CallRestrictions) (workers : Option CallRestrictions := none) : Requirements.Context :=
  Requirements.Context.ofProgram p faulty workers

private noncomputable def row (facts : List Requirements.Fact) (name : String) : List String :=
  facts.filterMap fun f => match f.use.goal with
    | .property .dispose (.var n) => if f.procedure = name then some n else none
    | _ => none

private theorem in_row : n ∈ row facts name ↔ Requirements.Has facts name (.property .dispose (.var n)) := by
  constructor
  · intro h
    obtain ⟨f,mem,hit⟩ := List.mem_filterMap.mp h
    split at hit
    next k goal =>
      split at hit
      · obtain rfl := Option.some.inj hit
        exact ⟨f,mem,by assumption,goal⟩
      · contradiction
    next => contradiction
  · rintro ⟨f,mem,atProc,goal⟩
    exact List.mem_filterMap.mpr ⟨f,mem,by simp [goal,atProc]⟩

private noncomputable def project (facts : List Requirements.Fact) (procs : List CheckedProc) : Rows :=
  procs.map fun q => (q.decl.name,row facts q.decl.name)

private theorem lookup_has (h : n ∈ ((project facts procs).lookup name).getD []) :
    Requirements.Has facts name (.property .dispose (.var n)) := by
  induction procs with
  | nil => simp [project] at h
  | cons q qs ih =>
    by_cases eq : name = q.decl.name
    · exact in_row.mp (by simpa [project,List.lookup,eq] using h)
    · apply ih
      simpa [project,List.lookup,show (name == q.decl.name) = false from beq_eq_false_iff_ne.mpr eq] using h

def Solution (p : Checked) (faulty : CallRestrictions) (known : Rows) : Prop :=
  ∃ workers bodies facts, p.procs.mapM (Requirements.prepare (context p faulty workers) (select p faulty)) = .ok bodies ∧
    Requirements.Closed (context p faulty workers) bodies facts ∧ known = project facts p.procs

theorem Solution.names (h : Solution p faulty known) : known.map Prod.fst = p.procs.map (·.decl.name) := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  simp [project,List.map_map,Function.comp_def]

end Analysis

def Admitted (p : Checked) (instances : List ProcInstance) : Prop :=
  ∃ rows, Requirements.infer p instances = .ok rows

private def Kept (proc : CheckedProc) (site : Analysis.Site) (t : Ty) : Prop :=
  ∃ passed i, Analysis.transferred site = some passed ∧ i ∈ (proc.unwindAt (Analysis.pc site)) ∧ i ∉ passed ∧
    proc.decl.slots[i]!.ty = t

private def Dropped (proc : CheckedProc) (site : Analysis.Site) (t : Ty) : Prop :=
  ∃ i yes no, Analysis.instruction site = .step (.drop i) yes no ∧ proc.decl.slots[i]!.ty = t

private theorem dropped_member {proc : CheckedProc} {site : Analysis.Site} (h : Dropped proc site t) :
    t ∈ (match Analysis.instruction site with
      | .step (Op.drop i) .. => [proc.decl.slots[i]!.ty]
      | _ => []) := by
  obtain ⟨i,yes,no,ins,ty⟩ := h
  rw [ins]
  exact List.mem_singleton.mpr ty.symm

private theorem kept_member {proc : CheckedProc} {site : Analysis.Site} {passed : List Nat}
    (transfer : Analysis.transferred site = some passed) (h : Kept proc site t) :
    t ∈ (((proc.unwindAt (Analysis.pc site))).filter (fun i => !passed.contains i)).map (fun i => proc.decl.slots[i]!.ty) := by
  obtain ⟨other,i,same,live,retained,ty⟩ := h
  have equal : other = passed := Option.some.inj (same.symm.trans transfer)
  subst other
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨live,by simpa [List.contains_iff_mem] using retained⟩,ty⟩

private theorem local_types {proc : CheckedProc} {site : Analysis.Site} {t : Ty}
    (wanted : Dropped proc site t ∨ Kept proc site t) : t ∈ Analysis.localTypes proc site := by
  unfold Analysis.localTypes Requirements.Site.disposals
  cases tr : site.transferred with
  | none =>
    rcases wanted with drop | ⟨_,_,someTr,_⟩
    · exact dropped_member drop
    · simp [Analysis.transferred,tr] at someTr
  | some passed =>
    apply List.mem_append.mpr
    exact wanted.elim (fun h => Or.inl (dropped_member h)) (fun h => Or.inr (kept_member tr h))

theorem Admitted.inferred (ok : Admitted p instances)
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true) :
    ∃ table, Nonempty (Requirements.Inference p instances [] table) := by
  obtain ⟨rows,checked⟩ := ok
  obtain ⟨_,member,resource⟩ := List.any_eq_true.mp enabled
  exact ⟨rows,(Requirements.inference_iff (Requirements.on_resource member resource)).mp checked⟩

theorem checked_summaries {p : Checked} {instances : List ProcInstance} {faulty : CallRestrictions}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : Admitted p instances) (restrictions : p.callRestrictions instances .noFault = .ok faulty) :
    ∃ known, Analysis.Solution p faulty known := by
  obtain ⟨_,⟨r⟩⟩ := accepted.inferred enabled
  obtain rfl := Except.ok.inj (restrictions.symm.trans r.effects)
  exact ⟨_,r.workers,r.bodies,r.facts,r.prepared,r.least.2.1,rfl⟩

/-- Local disposal obligations contribute their actual parameters to the inferred row. -/
theorem checked_local_argument {p : Checked} {proc : CheckedProc} {sites : List Analysis.Site}
    {chosen : Analysis.Site} {faulty : CallRestrictions} {t : Ty}
    (inferred : Analysis.Solution p faulty known) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (wanted : t ∈ Analysis.localTypes proc chosen) :
    ∃ row, (proc.decl.name,row) ∈ known ∧
      ∃ deps, t.dropParams p.records = some deps ∧ ∀ n ∈ deps, n ∈ proc.decl.params → n ∈ row := by
  obtain ⟨_,bs,fs,prepared,closed,rfl⟩ := inferred
  obtain ⟨b,hb,ready⟩ := Result.mapM_keeps prepared declared
  have use := (Requirements.prepared_uses ready body).1 chosen selected (chosen.dispose proc t)
    (List.mem_append_right _ (List.mem_map_of_mem wanted))
  obtain ⟨localFacts,reduced,inBody⟩ := use
  obtain ⟨deps,valid,need⟩ := Requirements.property_reduced (kind := .dispose) (ty := t) rfl reduced
    (fun f hf => closed.root b hb f (inBody f hf))
  exact ⟨_,List.mem_map_of_mem declared,deps,valid,fun n hn _ => Analysis.in_row.mpr (need n hn)⟩

/-- The local row includes the slot consumed at this exact drop instruction. -/
theorem drop_in_local_types {proc : CheckedProc} {chosen : Analysis.Site} {slot : Nat}
    (ins : Analysis.instruction chosen = .step (.drop slot) yes no) :
    proc.decl.slots[slot]!.ty ∈ Analysis.localTypes proc chosen :=
  local_types (.inl ⟨slot,yes,no,ins,rfl⟩)

/-- An unwind row includes precisely this retained caller obligation. -/
theorem retained_in_local_types {proc : CheckedProc} {chosen : Analysis.Site} {slot : Nat}
    (transfer : Analysis.transferred chosen = some passed)
    (unwind : slot ∈ (proc.unwindAt (Analysis.pc chosen))) (retained : slot ∉ passed) :
    proc.decl.slots[slot]!.ty ∈ Analysis.localTypes proc chosen :=
  local_types (.inr ⟨passed,slot,transfer,unwind,retained,rfl⟩)

/-- A closed caller that cannot discharge a conditional fault still needs a
    disposer for each resident it retained at that checked instruction. -/
theorem checked_closed_conditional_slot {p : Checked} {proc : CheckedProc} {s : Analysis.Site}
    (inferred : Analysis.Solution p faulty known) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : s ∈ sites)
    (guarded : s.conditional = some (app, passed)) (onUnwind : i ∈ (proc.unwindAt (s.pc)))
    (kept : i ∉ passed) (pending : faulty.callEffect app.name app.types = .conditional)
    (concrete : (Analysis.context p faulty).isConcrete proc.decl.name = true) :
    ∃ deps, proc.decl.slots[i]!.ty.dropParams p.records = some deps := by
  obtain ⟨workers, bs, fs, prepared, closed, _⟩ := inferred
  change (Analysis.context p faulty workers).isConcrete proc.decl.name = true at concrete
  obtain ⟨b, hb, ready⟩ := Result.mapM_keeps prepared declared
  have held : proc.decl.slots[i]!.ty ∈ s.held proc passed :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨onUnwind, by simpa [List.contains_iff_mem] using kept⟩)
  obtain ⟨_, reduced, included⟩ := Requirements.closed_guard_site closed ready hb body selected guarded held
  obtain ⟨deps, valid, _⟩ := Requirements.guarded_property rfl (Or.inr ⟨pending, concrete⟩) reduced included
  exact ⟨deps, valid⟩

private theorem checked_obligation {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {t : Ty}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : Disposal.Admitted p instances)
    (restrictions : p.callRestrictions instances .noFault = .ok faulty) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (obligation : Dropped proc chosen t ∨ Kept proc chosen t) :
    ∃ deps, t.dropParams p.records = some deps := by
  obtain ⟨known,computed⟩ := checked_summaries enabled accepted restrictions
  obtain ⟨_,_,deps,permitted,_⟩ := checked_local_argument computed declared body selected (local_types obligation)
  exact ⟨deps,permitted⟩

/-- A callee's required formal makes its checked actual type disposable. Any open
    caller parameters in its dependency summary propagate into that caller's row. -/
theorem checked_call_argument {p : Checked} {proc : CheckedProc} {sites : List Analysis.Site}
    {chosen : Analysis.Site} {faulty : CallRestrictions} {name formal : String} {t : Ty}
    (inferred : Analysis.Solution p faulty known) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (call : Analysis.instruction chosen = .step (.call name args actuals windows) yes no)
    (resolved : Analysis.bindings chosen = some binds) (bound : (formal,t) ∈ binds)
    (required : formal ∈ (known.lookup name).getD []) :
    ∃ needed, (proc.decl.name,needed) ∈ known ∧
      ∃ deps, t.dropParams p.records = some deps ∧ ∀ n ∈ deps, n ∈ proc.decl.params → n ∈ needed := by
  obtain ⟨_,bs,fs,prepared,closed,rfl⟩ := inferred
  obtain ⟨b,hb,ready⟩ := Result.mapM_keeps prepared declared
  obtain ⟨f,hf,atCallee,goal⟩ := Analysis.lookup_has required
  have nonempty : binds ≠ [] := by rintro rfl; cases bound
  let c : Requirements.Call := ⟨proc.decl.name,proc.decl.body[chosen.pc]!.location,binds⟩
  change chosen.instruction = _ at call
  change chosen.bindings = _ at resolved
  have edge := (Requirements.prepared_uses ready body).2 chosen selected (name,c) (by
    simp [Requirements.Site.call,call,resolved,nonempty,guard,c])
  obtain ⟨next,ok,inc⟩ := closed.call b hb f hf c (atCallee.symm ▸ edge)
  obtain ⟨deps,valid,need⟩ := Requirements.forwarded_property goal (c := c) bound ok inc
  exact ⟨_,List.mem_map_of_mem declared,deps,valid,fun n hn _ => Analysis.in_row.mpr (need n hn)⟩

/-- A slot retained in the caller through a recorded fault must admit implicit disposal.
    Transferred slots are outside this obligation. The body and restrictions are the
    ones actually computed by the checker. -/
theorem checked_unwind_slot {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {slot : Nat}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : Disposal.Admitted p instances)
    (restrictions : p.callRestrictions instances .noFault = .ok faulty) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (transferred : Analysis.transferred chosen = some passed)
    (onUnwind : slot ∈ (proc.unwindAt (Analysis.pc chosen))) (retained : slot ∉ passed) :
    ∃ deps, proc.decl.slots[slot]!.ty.dropParams p.records = some deps :=
  checked_obligation enabled accepted restrictions declared body selected
    (.inr ⟨passed,slot,transferred,onUnwind,retained,rfl⟩)

/-- The actual checker permits an explicit drop at a recorded site only if that
    slot’s concrete type or parameterized type admits implicit disposal. -/
theorem checked_drop_slot {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {slot : Nat}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : Disposal.Admitted p instances)
    (restrictions : p.callRestrictions instances .noFault = .ok faulty) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (instruction : Analysis.instruction chosen = .step (.drop slot) yes no) :
    ∃ deps, proc.decl.slots[slot]!.ty.dropParams p.records = some deps :=
  checked_obligation enabled accepted restrictions declared body selected
    (.inl ⟨slot,yes,no,instruction,rfl⟩)

end Vive.Core.Disposal
