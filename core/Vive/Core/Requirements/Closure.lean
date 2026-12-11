-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Memo.Proof
import Vive.Core.Requirements
import Vive.Core.Requirements.StructuralProof

/-! Evidence from the actual requirement graph. Both source uses and every
    substitution of a propagated predicate must reduce successfully. -/
namespace Vive.Core.Requirements

/-- Semantic memoization preserves the exact ordered sequence of source
    witnesses of the uncached worklist. -/
theorem Graph.facts_iff (g : Graph) (p : Context) :
    g.facts p = .ok fs ↔ Analysis.Reachable.Scan (g.consequences p) g.roots [] fs :=
  Analysis.Reachable.memoFromRoots_iff _ _

theorem Graph.facts_scan (g : Graph) (p : Context) (ok : g.facts p = .ok fs) :
    Analysis.Reachable.Scan (g.consequences p) g.roots [] fs :=
  (g.facts_iff p).mp ok

theorem Graph.facts_error {g : Graph}
    (fail : Analysis.Reachable.Refusal (g.consequences p) g.roots [] tried culprit msg) : g.facts p = .error msg :=
  Analysis.Reachable.memoFromRoots_error _ fail

theorem mapM_member {f : α → Result β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) (present : x ∈ xs) : ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases present
  | cons head tail ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨first,atHead,rest⟩ := Result.bind_ok ok
    obtain ⟨later,atTail,returned⟩ := Result.bind_ok rest
    obtain rfl := Except.ok.inj returned
    rcases List.mem_cons.mp present with rfl | member
    · exact ⟨first,List.mem_cons_self,atHead⟩
    · obtain ⟨y,hy,found⟩ := ih atTail member
      exact ⟨y,List.mem_cons_of_mem _ hy,found⟩

theorem indexed_iff {edges : List (String × Call)} :
    edge ∈ (indexCalls edges)[name]?.getD [] ↔ (name,edge) ∈ edges := by
  induction edges with
  | nil => simp [indexCalls]
  | cons x xs ih =>
    obtain ⟨n,c⟩ := x
    by_cases same : n=name
    · subst n; simp_all [indexCalls]
    · simp_all [indexCalls,Std.HashMap.getElem?_insert,Ne.symm same]

private theorem sequences {f : α → Result (List β)} {xs : List α} (allowed : List β) :
    (∃ ys, xs.mapM f = .ok ys ∧ ys.flatten ⊆ allowed) ↔
    ∀ x ∈ xs, ∃ more, f x = .ok more ∧ more ⊆ allowed := by
  constructor
  · rintro ⟨ys,got,ok⟩ x hx
    obtain ⟨y,m,hit⟩ := mapM_member got hx
    exact ⟨y,hit,fun _ h => ok (List.mem_flatten.mpr ⟨_,m,h⟩)⟩
  intro all
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨⟨y,one,valid⟩,others⟩ := List.forall_mem_cons.mp all
    obtain ⟨more,ran,rest⟩ := ih others
    refine ⟨y::more,?_,fun _ h => (List.mem_append.mp h).elim (@valid _) (@rest _)⟩
    simp [List.mapM_cons,one,ran,bind,Except.bind,pure,Except.pure]

structure Closed (p : Context) (bodies : List Body) (facts : List Fact) : Prop where
  root : ∀ b ∈ bodies, ∀ f ∈ b.roots, f ∈ facts
  call : ∀ b ∈ bodies, ∀ f ∈ facts, ∀ c, (f.procedure,c) ∈ b.calls →
    ∃ next, c.forward p f = .ok next ∧ ∀ item ∈ next, item ∈ facts

def Generated (g : Graph) (p : Context) (fs : List Fact) :=
  g.roots ⊆ fs ∧ ∀ f ∈ fs, ∃ ys, g.consequences p f = .ok ys ∧ ys ⊆ fs

theorem Generated.atCall (h : Generated g p fs) (known : f ∈ fs)
    (uses : c ∈ g.callers[f.procedure]?.getD []) : ∃ next, c.forward p f = .ok next ∧ next ⊆ fs := by
  obtain ⟨_,hit,more⟩ := h.2 f known
  obtain ⟨ys,forwarded,eq⟩ := Result.bind_ok hit
  cases Except.ok.inj eq
  exact (sequences fs).mp ⟨ys,forwarded,more⟩ _ uses

theorem generated_iff {bodies : List Body} :
    Generated (Graph.seeded bodies seeds) p fs ↔ seeds ⊆ fs ∧ Closed p bodies fs := by
  constructor
  · intro valid
    refine ⟨fun _ h => valid.1 (List.mem_append_left _ h),?_,?_⟩
    · intro b hb f used
      exact valid.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,hb,used⟩))
    intro b hb f known c link
    exact valid.atCall known (indexed_iff.mpr (List.mem_flatMap.mpr ⟨b,hb,link⟩))
  rintro ⟨seed,h⟩
  constructor
  · intro x m
    rcases List.mem_append.mp m with s | b
    · exact seed s
    obtain ⟨b,hb,found⟩ := List.mem_flatMap.mp b
    exact h.root b hb x found
  intro f used
  let g := Graph.seeded bodies seeds
  let sources := g.callers[f.procedure]?.getD []
  have each : ∀ c ∈ sources, ∃ next, c.forward p f = .ok next ∧ next ⊆ fs := by
    intro c mem
    obtain ⟨b,hb,attached⟩ := List.mem_flatMap.mp (indexed_iff.mp mem)
    exact h.call b hb f used c attached
  obtain ⟨ys,ran,all⟩ := (sequences fs).mpr each
  exact ⟨ys.flatten,by change (sources.mapM _ >>= _) = _; rw [ran]; rfl,all⟩

theorem Graph.solution {g : Graph} (read_ : g.facts p = .ok fs) :
    Generated g p fs ∧ (∀ allowed, Generated g p allowed → fs ⊆ allowed) := by
  obtain ⟨_,reach,closed⟩ := Analysis.Reachable.reachableFromRoots_exact
    (Analysis.Reachable.result_of_scan (g.facts_scan p read_))
  refine ⟨⟨fun _ h => (reach _).mpr (.root h),closed⟩,fun allowed valid i m => ?_⟩
  have path := (reach i).mp m
  clear m
  induction path with
  | root mem => exact valid.1 mem
  | step _ called mem ih =>
    obtain ⟨_,h,all⟩ := valid.2 _ ih
    cases Except.ok.inj (h.symm.trans called)
    exact all mem

theorem Graph.solvable {g : Graph} : (∃ result, g.solve p = .ok result) ↔ ∃ xs, Generated g p xs := by
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨fs,ran,_⟩ := Result.bind_ok ok
    exact ⟨fs,(Graph.solution ran).1⟩
  intro h
  obtain ⟨fs,go⟩ := (Analysis.Reachable.admits_iff_finite_solution (roots := g.roots) (callees := g.consequences p)).mpr h
  have eq := (g.facts_iff p).mpr (Analysis.Reachable.reachableFromRoots_scan go)
  exact ⟨Table.ofFacts fs,by simp [Graph.solve,eq,bind,Except.bind,pure,Except.pure]⟩

/-- Finite source witnesses suffice exactly when every call substitution
    succeeds and all its normalized consequences are justified. -/
theorem solves_iff :
    (∃ result, (Graph.seeded bodies seeds).solve p = .ok result) ↔ ∃ facts, seeds ⊆ facts ∧ Closed p bodies facts := by
  simp only [Graph.solvable,generated_iff]

theorem least (done : (Graph.seeded bodies seeds).solve p = .ok table) :
    ∃ fs, table = Table.ofFacts fs ∧ seeds ⊆ fs ∧ Closed p bodies fs ∧
      ∀ allowed, seeds ⊆ allowed → Closed p bodies allowed → fs ⊆ allowed := by
  obtain ⟨fs,run,e⟩ := Result.bind_ok done
  obtain ⟨valid,best⟩ := Graph.solution run
  obtain ⟨seeds_,closed⟩ := generated_iff.mp valid
  exact ⟨fs,(Except.ok.inj e).symm,seeds_,closed,fun _ h k => best _ (generated_iff.mpr ⟨h,k⟩)⟩

/-- A published row comes from the least set generated by the program's uses
    and checked substitutions. A cycle without a demanding use contributes nothing. -/
theorem solve_exact {g : Graph} (ok : g.solve p = .ok table) :
    ∃ facts, table = Table.ofFacts facts ∧
      ∀ f, f ∈ facts ↔ Analysis.Reachable.Reach g.roots (g.consequences p) f := by
  obtain ⟨facts,walk,returned⟩ := Result.bind_ok ok
  exact ⟨facts,(Except.ok.inj returned).symm,(Analysis.Reachable.reachableFromRoots_exact (Analysis.Reachable.result_of_scan (g.facts_scan p walk))).2.1⟩

theorem solved (ok : (Graph.ofBodies bodies).solve p = .ok table) :
    ∃ facts, Closed p bodies facts := by
  obtain ⟨fs,_,_,closed,_⟩ := least (seeds := []) ok
  exact ⟨fs,closed⟩

def Has (facts : List Fact) (name : String) (goal : Predicate) : Prop :=
  ∃ f ∈ facts, f.procedure = name ∧ f.use.goal = goal

theorem property_reduced {use : Use} (goal : use.goal = .property kind ty)
    (ok : reduce p name use = .ok localFacts) (included : ∀ f ∈ localFacts, f ∈ facts) :
    ∃ deps, kind.parameters p.program.records ty = some deps ∧ ∀ n ∈ deps, Has facts name (.property kind (.var n)) := by
  obtain ⟨g,loc,why,body⟩ := use
  cases goal
  cases valid : kind.parameters p.program.records ty with
  | none => simp [reduce,valid] at ok
  | some deps =>
    refine ⟨deps,rfl,?_⟩
    simp only [reduce,valid,pure,Except.pure,Except.ok.injEq] at ok
    subst localFacts
    intro n needed
    exact ⟨_,included _ (List.mem_map_of_mem needed),rfl,rfl⟩

/-- A selected non-faulting call imposes no disposal obligation on a retained slot. -/
theorem safe_guard {ctx : Context} {app : ProcInstance} (safe : ctx.faults.callEffect app.name app.types = .safe) :
    reduce ctx name ⟨.disposeOnFault app ty, loc, why, selected⟩ = .ok [] := by
  simp [reduce, safe, pure, Except.pure]

/-- A faulting selection, or a closed caller lacking a proof of safety, must
    discharge precisely the same type duty as an ordinary unwind. -/
theorem guarded_property {ctx : Context} {u : Use} (goal : u.goal = .disposeOnFault app ty)
    (active : ctx.faults.callEffect app.name app.types = .excluded ∨
      ctx.faults.callEffect app.name app.types = .conditional ∧ ctx.isConcrete name = true)
    (ok : reduce ctx name u = .ok localFacts) (included : ∀ f ∈ localFacts, f ∈ facts) :
    ∃ deps, Property.dispose.parameters ctx.program.records ty = some deps ∧
      ∀ n ∈ deps, Has facts name (.property .dispose (.var n)) := by
  have same : reduce ctx name u = reduce ctx name {u with goal := .property .dispose ty} := by
    obtain ⟨g, loc, why, body⟩ := u
    cases goal
    rcases active with yes | ⟨pending, closed⟩
    · simp [reduce, yes]
    · simp [reduce, pending, closed]
  exact property_reduced (use := {u with goal := .property .dispose ty}) rfl (same ▸ ok) included

theorem local_guard {s : Site} (guarded : s.conditional = some (app, passed)) (held : t ∈ s.held q passed) :
    s.guarded q app t ∈ s.uses q p := by
  unfold Site.uses
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨(app, passed), by simp [guarded], List.mem_map_of_mem held⟩

/-- An open condition survives on each parameter whose value would need
    disposal. An already mandatory concrete type preserves the condition itself. -/
theorem pending_guard {ctx : Context} {u : Use} (goal : u.goal = .disposeOnFault app ty)
    (pending : ctx.faults.callEffect app.name app.types = .conditional)
    (generic : ctx.isConcrete name = false)
    (ok : reduce ctx name u = .ok localFacts) (included : ∀ f ∈ localFacts, f ∈ facts) :
    match Property.dispose.parameters ctx.program.records ty with
    | none => Has facts name (.disposeOnFault app ty)
    | some ps => ∀ n ∈ ps, Has facts name (.disposeOnFault app (.var n)) := by
  obtain ⟨g,loc,why,body⟩ := u
  cases goal
  cases valid : Property.dispose.parameters ctx.program.records ty with
  | none =>
    simp [reduce, guardedResidents, pending, generic, valid, pure, Except.pure] at ok
    subst localFacts
    exact ⟨⟨name, ⟨.disposeOnFault app ty, loc, why, body⟩⟩,
      included _ (List.mem_singleton_self _), rfl, rfl⟩
  | some params =>
    simp [reduce, guardedResidents, pending, generic, valid, pure, Except.pure] at ok
    subst localFacts
    intro n hn
    exact ⟨_, included _ (List.mem_map_of_mem hn), rfl, rfl⟩

theorem prepared_inputs (ok : prepare p choose q = .ok b)
    (scanned : q.filterMapReachable choose = .ok sites) :
    ∃ extra, p.workers.elim (pure []) (fun _ => Parallel.requirements p.program q) = .ok extra ∧
      (∀ use ∈ initialUses p q ++ extra ++ sites.flatMap (Site.uses q p.program),
        ∃ fs, reduce p q.decl.name use = .ok fs ∧ ∀ f ∈ fs, f ∈ b.roots) ∧
      b.calls = callbackCalls p q ++ sites.filterMap (Site.call q) := by
  unfold prepare at ok
  rw [scanned] at ok
  simp only [pure_bind, Except.bind, Bind.bind] at ok
  obtain ⟨extra,workersOk,rest⟩ := Result.bind_ok ok
  obtain ⟨objects,_,rest⟩ := Result.bind_ok rest
  obtain ⟨rows,normalized,returned⟩ := Result.bind_ok rest
  obtain rfl := Except.ok.inj returned
  refine ⟨extra,workersOk,?_,rfl⟩
  intro use used
  obtain ⟨fs,part,checked⟩ := mapM_member normalized (List.mem_append_left objects used)
  exact ⟨fs,checked,fun f hf => List.mem_flatten.mpr ⟨fs,part,hf⟩⟩

theorem prepared_uses (ok : prepare p choose q = .ok b)
    (scanned : q.filterMapReachable choose = .ok sites) :
    (∀ s ∈ sites, ∀ use ∈ s.uses q p.program,
      ∃ fs, reduce p q.decl.name use = .ok fs ∧ ∀ f ∈ fs, f ∈ b.roots) ∧
    (∀ s ∈ sites, ∀ edge, s.call q = some edge → edge ∈ b.calls) := by
  obtain ⟨_,_,seeds,edges⟩ := prepared_inputs ok scanned
  refine ⟨fun s hs u hu => seeds u (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,hs,hu⟩)),?_⟩
  intro s hs edge atSite
  rw [edges]
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨s,hs,atSite⟩)

/-- A retained slot at a recorded conditional call contributes the reduced
    guarded facts to the actual closed solution. -/
theorem closed_guard_site {ctx : Context} {s : Site} (closed : Closed ctx bodies facts)
    (ready : prepare ctx choose q = .ok b) (member : b ∈ bodies)
    (scanned : q.filterMapReachable choose = .ok sites) (atSite : s ∈ sites)
    (guarded : s.conditional = some (app, passed)) (held : t ∈ s.held q passed) :
    ∃ fs, reduce ctx q.decl.name (s.guarded q app t) = .ok fs ∧ ∀ f ∈ fs, f ∈ facts := by
  obtain ⟨fs, reduced, atRoot⟩ :=
    (prepared_uses ready scanned).1 s atSite (s.guarded q app t) (local_guard guarded held)
  exact ⟨fs, reduced, fun f hf => closed.root b member f (atRoot f hf)⟩

/-- Every represented field reached from a concrete shared element permits sharing. -/
theorem concrete_shared_element
    (ok : Property.sharedElement.parameters rs t = some [])
    (path : Analysis.Reachable.Reach [t] (ParamStep.children (ThreadAccess.share.step rs)) u) :
    (ThreadAccess.share.step rs u).isSome ∧ ParamStep.parameters (ThreadAccess.share.step rs) u = [] := by
  obtain ⟨permitted,closed⟩ := Ty.collectParams_covers ok path
  exact ⟨permitted, List.eq_nil_iff_forall_not_mem.mpr (by simpa using closed)⟩

theorem forwarded_property {c : Call} {f : Fact} (required : f.use.goal = .property k (.var n))
    (bound : (n,t) ∈ c.bindings) (ok : c.forward p f = .ok next) (included : ∀ x ∈ next, x ∈ facts) :
    ∃ deps, k.parameters p.program.records t = some deps ∧ ∀ d ∈ deps, Has facts c.caller (.property k (.var d)) := by
  obtain ⟨rows,normalized,returned⟩ := Result.bind_ok ok
  obtain rfl := Except.ok.inj returned
  have actual : Predicate.property k t ∈ c.actuals f.use.goal := by
    rw [required]
    exact List.mem_filterMap.mpr ⟨(n,t),bound,by simp⟩
  obtain ⟨fs,part,reduced⟩ := mapM_member normalized actual
  exact property_reduced rfl reduced (fun x hx => included x (List.mem_flatten.mpr ⟨fs,part,hx⟩))

/-- Substitution can turn an open condition into a definite caller unwind. -/
theorem forwarded_guard {c : Call} {f : Fact} {p : Context} (required : f.use.goal = .disposeOnFault app ty)
    (faults : p.faults.callEffect app.name (app.subst c.bindings).types = .excluded)
    (ok : c.forward p f = .ok next) (included : ∀ x ∈ next, x ∈ facts) :
    ∃ deps, Property.dispose.parameters p.program.records (ty.subst c.bindings) = some deps ∧
      ∀ n ∈ deps, Has facts c.caller (.property .dispose (.var n)) := by
  obtain ⟨rows,normalized,returned⟩ := Result.bind_ok ok
  obtain rfl := Except.ok.inj returned
  have actual : Predicate.disposeOnFault (app.subst c.bindings) (ty.subst c.bindings) ∈ c.actuals f.use.goal := by
    simp [required, Call.actuals, Predicate.subst]
  obtain ⟨fs,part,reduced⟩ := mapM_member normalized actual
  exact guarded_property rfl (Or.inl faults) reduced (fun x hx => included x (List.mem_flatten.mpr ⟨fs,part,hx⟩))

end Vive.Core.Requirements
