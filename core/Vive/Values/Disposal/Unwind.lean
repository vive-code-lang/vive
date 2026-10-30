-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Disposal

/-! Implicit disposal at a recorded drop or caller unwind site. The full proof target imports
this module separately from the native compiler. -/

namespace Vive.Values.Disposal

private theorem checked_bind {action : Result α} {f : α → Result β} {result : β}
    (checked : (action >>= f) = .ok result) :
    ∃ value, action = .ok value ∧ f value = .ok result := by
  cases action with
  | error msg => cases checked
  | ok value => exact ⟨value,rfl,checked⟩

private theorem accumulate_steps {items : List α} {initial final : β}
    {write : α → β → Result (ForInStep β)} {le : β → β → Prop} {picked : α → Prop} {has : β → Prop}
    (ordered : ∀ s, le s s) (trans : ∀ {x y z}, le x y → le y z → le x z)
    (keep : ∀ {x y}, le x y → has x → has y)
    (one : ∀ i old made, write i old = .ok made →
      ∃ next, made = .yield next ∧ le old next ∧ (picked i → has next))
    (checked : forIn items initial write = .ok final) :
    le initial final ∧ ((∃ i ∈ items, picked i) → has final) := by
  induction items generalizing initial with
  | nil =>
    have same : initial = final := by simpa [pure,Except.pure] using checked
    subst final
    exact ⟨ordered _,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at checked
    obtain ⟨made,h,tail⟩ := checked_bind checked
    obtain ⟨next,rfl,first,inserted⟩ := one x initial made h
    obtain ⟨last,present⟩ := ih tail
    refine ⟨trans first last,?_⟩
    rintro ⟨i,member,wanted⟩
    rcases List.mem_cons.mp member with same | later
    · cases same
      exact keep last (inserted wanted)
    · exact present ⟨i,later,wanted⟩

private abbrev Sites := Array (String × Ty)

private noncomputable abbrev appendAt (loc : String) (t : Ty) (seen : Sites) :
    Result (ForInStep Sites) :=
  .ok (.yield (seen.push (loc,t)))

private theorem appended_types {types : List Ty} {loc : String} {acc final : Sites}
    (ok : forIn types acc (appendAt loc) = .ok final) :
    final.toList = acc.toList ++ types.map (loc,·) := by
  induction types generalizing acc with
  | nil =>
    have eq : acc = final := by simpa [pure,Except.pure] using ok
    simp [← eq]
  | cons t rest ih =>
    rw [List.forIn_cons] at ok
    have done := ih (acc := acc.push (loc,t)) ok
    simpa [List.append_assoc] using done

private def Kept (proc : CheckedProc) (site : Analysis.Site) (t : Ty) : Prop :=
  ∃ passed i, Analysis.transferred site = some passed ∧ i ∈ proc.unwind[Analysis.pc site]! ∧ i ∉ passed ∧
    proc.decl.slots[i]!.ty = t

private theorem emitted_member {types : List Ty} {loc chosen : String} {t : Ty}
    {acc : Sites} {picked : Prop}
    (step : (do
      let next ← forIn types acc (appendAt loc)
      pure (ForInStep.yield next)) = .ok made)
    (inserted : picked → loc = chosen ∧ t ∈ types) :
    ∃ next, made = .yield next ∧ acc.toList.Sublist next.toList ∧
      (picked → (chosen,t) ∈ next.toList) := by
  obtain ⟨next,walk,returned⟩ := checked_bind step
  have contents := appended_types walk
  have yielded := (Except.ok.inj returned).symm
  refine ⟨next,yielded,?_,?_⟩
  · rw [contents]
    exact List.sublist_append_left _ _
  · intro h
    obtain ⟨rfl,mem⟩ := inserted h
    rw [contents]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,mem,rfl⟩))

private def Dropped (proc : CheckedProc) (site : Analysis.Site) (t : Ty) : Prop :=
  ∃ i yes no, Analysis.instruction site = .step (.drop i) yes no ∧ proc.decl.slots[i]!.ty = t

private theorem dropped_member {proc : CheckedProc} {site : Analysis.Site} (h : Dropped proc site t) :
    t ∈ (match Analysis.instruction site with
      | .step (.drop i) .. => [proc.decl.slots[i]!.ty]
      | _ => []) := by
  obtain ⟨i,yes,no,ins,ty⟩ := h
  rw [ins]
  exact List.mem_singleton.mpr ty.symm

private theorem kept_member {proc : CheckedProc} {site : Analysis.Site} {passed : List Nat}
    (transfer : Analysis.transferred site = some passed) (h : Kept proc site t) :
    t ∈ ((proc.unwind[Analysis.pc site]!).filter (fun i => !passed.contains i)).map (fun i => proc.decl.slots[i]!.ty) := by
  obtain ⟨other,i,same,live,retained,ty⟩ := h
  have equal : other = passed := Option.some.inj (same.symm.trans transfer)
  subst other
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨live,by simpa [List.contains_iff_mem] using retained⟩,ty⟩

/-- A declaration contributes a concrete type to the actual instruction's scan. -/
private def MustInclude (known : List (String × List String)) (proc : CheckedProc)
    (site : Analysis.Site) (t : Ty) : Prop :=
  ∀ types, Analysis.requiredTypes known proc site = .ok types → t ∈ types

private theorem local_types {proc : CheckedProc} {site : Analysis.Site} {t : Ty}
    (wanted : Dropped proc site t ∨ Kept proc site t) : t ∈ Analysis.localTypes proc site := by
  unfold Analysis.localTypes
  cases tr : Analysis.transferred site with
  | none =>
    rcases wanted with drop | ⟨_,_,someTr,_⟩
    · exact dropped_member drop
    · simp [tr] at someTr
  | some passed =>
    apply List.mem_append.mpr
    exact wanted.elim (fun h => Or.inl (dropped_member h)) (fun h => Or.inr (kept_member tr h))

private theorem local_required {proc : CheckedProc} {site : Analysis.Site}
    (h : t ∈ Analysis.localTypes proc site) : MustInclude known proc site t := by
  intro types checked
  unfold Analysis.requiredTypes at checked
  split at checked
  · split at checked
    · have eq := Except.ok.inj checked
      rw [← eq]
      exact List.mem_append.mpr (.inl h)
    · contradiction
  · have eq := Except.ok.inj checked
    rwa [← eq]

/-- Follow any type contributed by the selected instruction through the real accumulator. -/
private theorem required_in_disposal {proc : CheckedProc} {chosen : Analysis.Site}
    (admitted : Analysis.infer records known proc code = .ok result)
    (selected : chosen ∈ code) (wanted : MustInclude known proc chosen t) :
    ∃ deps, t.dropParams records = some deps ∧ ∀ n ∈ deps, n ∈ proc.decl.params → n ∈ result := by
  obtain ⟨sites,build,rest⟩ := checked_bind admitted
  obtain ⟨needed,checked,returned⟩ := checked_bind rest
  let loc := proc.decl.body[Analysis.pc chosen]!.location
  have contains : (loc,t) ∈ sites.toList := by
    have progress := accumulate_steps (le := fun a b : Sites => a.toList.Sublist b.toList)
      (picked := fun site => site = chosen) (has := fun a => (loc,t) ∈ a.toList)
      (fun a => .refl a.toList) (fun x y => x.trans y) (fun order mem => order.subset mem)
      (checked := build) (one := by
        intro site old made step
        obtain ⟨types,read,tail⟩ := checked_bind step
        apply emitted_member tail
        rintro rfl
        exact ⟨rfl,wanted types read⟩)
    exact progress.2 ⟨chosen,selected,rfl⟩
  obtain ⟨deps,permission,mem⟩ := requirements_sound checked contains
  have same := (Except.ok.inj returned).symm
  refine ⟨deps,permission,?_⟩
  intro n hn declared
  rw [same]
  exact List.mem_filter.mpr ⟨declared,List.contains_iff_mem.mpr (mem n hn)⟩

/-- Select a successful checking pass for the named procedure from the full pass. -/
private theorem mapped_member {f : α → Result β} {xs : List α} {ys : List β}
    (done : xs.mapM f = .ok ys) (mem : x ∈ xs) :
    ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases mem
  | cons h rest ih =>
    rw [List.mapM_cons] at done
    obtain ⟨first,hf,tail⟩ := checked_bind done
    obtain ⟨other,ho,returned⟩ := checked_bind tail
    have eq : first :: other = ys := Except.ok.inj returned
    subst ys
    rcases List.mem_cons.mp mem with same | later
    · subst x
      exact ⟨first,by simp,hf⟩
    · obtain ⟨y,hy,valid⟩ := ih ho later
      exact ⟨y,List.mem_cons_of_mem _ hy,valid⟩

/-- Acceptance yields the exact table computed by the disposal checker. -/
theorem checked_summaries {p : Checked} {instances : List ProcInstance} {faulty : CallRestrictions}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : checkDisposal p instances = .ok ())
    (restrictions : p.callRestrictions instances false = .ok faulty) :
    ∃ known, Analysis.summaries p faulty = .ok known := by
  delta checkDisposal at accepted
  simp only [enabled, restrictions, Bool.not_true, Bool.false_eq_true, if_false, Bind.bind,
    Except.bind,pure,Except.pure] at accepted
  obtain ⟨known,found,_⟩ := checked_bind accepted
  exact ⟨known,found⟩

private theorem summary_obligation {p : Checked} {proc : CheckedProc} {sites : List Analysis.Site}
    {chosen : Analysis.Site} {faulty : CallRestrictions}
    (inferred : Analysis.summaries p faulty = .ok known) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (wanted : MustInclude known proc chosen t) :
    ∃ required, (proc.decl.name,required) ∈ known ∧
      ∃ deps, t.dropParams p.records = some deps ∧ ∀ n ∈ deps, n ∈ proc.decl.params → n ∈ required := by
  obtain ⟨bodies,prepared,solved⟩ := checked_bind inferred
  have fixed := close_fixed solved
  obtain ⟨pair,member,row⟩ := mapped_member prepared declared
  have pairEq : (proc,sites) = pair := by
    simpa [body,Bind.bind,Except.bind,pure,Except.pure] using row
  subst pair
  obtain ⟨out,found,pass⟩ := mapped_member fixed member
  obtain ⟨required,ran,returned⟩ := checked_bind pass
  have eq : (proc.decl.name,required) = out := Except.ok.inj returned
  exact ⟨required,eq.symm ▸ found,required_in_disposal ran selected wanted⟩

/-- Local disposal obligations contribute their actual parameters to the inferred row. -/
theorem checked_local_argument {p : Checked} {proc : CheckedProc} {sites : List Analysis.Site}
    {chosen : Analysis.Site} {faulty : CallRestrictions} {t : Ty}
    (inferred : Analysis.summaries p faulty = .ok known) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (wanted : t ∈ Analysis.localTypes proc chosen) :
    ∃ row, (proc.decl.name,row) ∈ known ∧
      ∃ deps, t.dropParams p.records = some deps ∧ ∀ n ∈ deps, n ∈ proc.decl.params → n ∈ row :=
  summary_obligation inferred declared body selected (local_required wanted)

/-- The local row includes the slot consumed at this exact drop instruction. -/
theorem drop_in_local_types {proc : CheckedProc} {chosen : Analysis.Site} {slot : Nat}
    (ins : Analysis.instruction chosen = .step (.drop slot) yes no) :
    proc.decl.slots[slot]!.ty ∈ Analysis.localTypes proc chosen :=
  local_types (.inl ⟨slot,yes,no,ins,rfl⟩)

/-- An unwind row includes precisely this retained caller obligation. -/
theorem retained_in_local_types {proc : CheckedProc} {chosen : Analysis.Site} {slot : Nat}
    (transfer : Analysis.transferred chosen = some passed)
    (unwind : slot ∈ proc.unwind[Analysis.pc chosen]!) (retained : slot ∉ passed) :
    proc.decl.slots[slot]!.ty ∈ Analysis.localTypes proc chosen :=
  local_types (.inr ⟨passed,slot,transfer,unwind,retained,rfl⟩)

private theorem checked_obligation {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {t : Ty}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : checkDisposal p instances = .ok ())
    (restrictions : p.callRestrictions instances false = .ok faulty) (declared : proc ∈ p.procs)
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
    (inferred : Analysis.summaries p faulty = .ok known) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (call : Analysis.instruction chosen = .step (.call name args actuals windows) yes no)
    (resolved : Analysis.bindings chosen = some binds) (bound : (formal,t) ∈ binds)
    (required : formal ∈ (known.lookup name).getD []) :
    ∃ needed, (proc.decl.name,needed) ∈ known ∧
      ∃ deps, t.dropParams p.records = some deps ∧ ∀ n ∈ deps, n ∈ proc.decl.params → n ∈ needed := by
  apply summary_obligation inferred declared body selected
  intro types checked
  simp only [Analysis.requiredTypes,call,resolved,pure,Except.pure,Except.ok.injEq] at checked
  rw [← checked]
  apply List.mem_append.mpr
  right
  apply List.mem_filterMap.mpr
  exact ⟨(formal,t),bound,by simpa using required⟩

/-- A slot retained in the caller through a recorded fault must admit implicit disposal.
    Transferred slots are outside this obligation. The body and restrictions are the
    ones actually computed by the checker. -/
theorem checked_unwind_slot {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {slot : Nat}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : checkDisposal p instances = .ok ())
    (restrictions : p.callRestrictions instances false = .ok faulty) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (transferred : Analysis.transferred chosen = some passed)
    (onUnwind : slot ∈ proc.unwind[Analysis.pc chosen]!) (retained : slot ∉ passed) :
    ∃ deps, proc.decl.slots[slot]!.ty.dropParams p.records = some deps :=
  checked_obligation enabled accepted restrictions declared body selected
    (.inr ⟨passed,slot,transferred,onUnwind,retained,rfl⟩)

/-- The actual checker permits an explicit drop at a recorded site only if that
    slot’s concrete type or parameterized type admits implicit disposal. -/
theorem checked_drop_slot {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {slot : Nat}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : checkDisposal p instances = .ok ())
    (restrictions : p.callRestrictions instances false = .ok faulty) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (instruction : Analysis.instruction chosen = .step (.drop slot) yes no) :
    ∃ deps, proc.decl.slots[slot]!.ty.dropParams p.records = some deps :=
  checked_obligation enabled accepted restrictions declared body selected
    (.inl ⟨slot,yes,no,instruction,rfl⟩)

end Vive.Values.Disposal
