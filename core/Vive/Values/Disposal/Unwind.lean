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

/-- Follow a selected site through the real accumulator and the declared-parameter projection. -/
private theorem required_in_disposal {proc : CheckedProc} {chosen : Analysis.Site}
    (admitted : Analysis.infer records known proc code = .ok result)
    (selected : chosen ∈ code) (live : Dropped proc chosen t ∨ Kept proc chosen t) :
    ∃ deps, t.dropParams records = some deps ∧ ∀ n ∈ deps, n ∈ proc.decl.params → n ∈ result := by
  obtain ⟨sites,build,rest⟩ := checked_bind admitted
  obtain ⟨needed,checked,returned⟩ := checked_bind rest
  let loc := proc.decl.body[Analysis.pc chosen]!.location
  have contains : (loc,t) ∈ sites.toList := by
    have progress := accumulate_steps (le := fun a b : Sites => a.toList.Sublist b.toList)
      (picked := fun site => proc.decl.body[Analysis.pc site]!.location = loc ∧ (Dropped proc site t ∨ Kept proc site t))
      (has := fun a => (loc,t) ∈ a.toList)
      (fun a => .refl a.toList) (fun x y => x.trans y) (fun order mem => order.subset mem)
      (checked := build) (one := by
        intro site old made step
        cases trans : Analysis.transferred site with
        | none =>
          simp only [trans,Bind.bind,Except.bind,pure,Except.pure] at step
          split at step <;> first
            | apply emitted_member step
            | (split at step <;> first | apply emitted_member step | contradiction)
          all_goals
            rintro ⟨location,obligation⟩
            rcases obligation with explicit | ⟨other,i,h,_⟩
            · refine ⟨location,?_⟩
              have mem := dropped_member explicit
              first | exact mem | exact List.mem_append.mpr (.inl mem)
            · simp [trans] at h
        | some passed =>
          simp only [trans,Bind.bind,Except.bind,pure,Except.pure] at step
          split at step <;> first
            | apply emitted_member step
            | (split at step <;> first | apply emitted_member step | contradiction)
          all_goals
            rintro ⟨location,obligation⟩
            refine ⟨location,?_⟩
            rcases obligation with explicit | held
            · have mem := dropped_member explicit
              simp only [List.mem_append]
              first | exact Or.inl mem | exact Or.inl (Or.inl mem)
            · have mem := kept_member trans held
              simp only [List.mem_append]
              first | exact Or.inr mem | exact Or.inl (Or.inr mem))
    exact progress.2 ⟨chosen,selected,rfl,live⟩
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

private theorem checked_obligation {p : Checked} {instances : List ProcInstance} {proc : CheckedProc}
    {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site} {t : Ty}
    (enabled : p.records.any (fun r => r.isResource || r.isHostOwned) = true)
    (accepted : checkDisposal p instances = .ok ())
    (restrictions : p.callRestrictions instances false = .ok faulty) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (obligation : Dropped proc chosen t ∨ Kept proc chosen t) :
    ∃ deps, t.dropParams p.records = some deps := by
  delta checkDisposal at accepted
  simp only [enabled,restrictions,Bool.not_true,Bool.false_eq_true,if_false,Bind.bind,Except.bind,
    pure,Except.pure] at accepted
  obtain ⟨bodies,prepared,closed⟩ := checked_bind accepted
  obtain ⟨final,solved,_⟩ := checked_bind closed
  have fixed := close_fixed solved
  obtain ⟨pair,member,row⟩ := mapped_member prepared declared
  have pairEq : (proc,sites) = pair := by
    simpa [body,Bind.bind,Except.bind,pure,Except.pure] using row
  subst pair
  obtain ⟨out,_,pass⟩ := mapped_member fixed member
  obtain ⟨requirements,ran,_⟩ := checked_bind pass
  obtain ⟨deps,permission,_⟩ := required_in_disposal ran selected obligation
  exact ⟨deps,permission⟩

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
