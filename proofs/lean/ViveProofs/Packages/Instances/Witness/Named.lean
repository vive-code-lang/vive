-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances.Witness.Dependence
import ViveProofs.Packages.WorkerLookup

/-! On a selected worker graph, direct binding makes the name
    exclusion set precise for every typed call. -/
namespace ViveProofs.Packages.Instances.Witness
open Vive.Core

variable {p : Checked} {policy : CallPolicy} {r : CallRestrictions} {i : ProcInstance}

/-- Reusing the original bodies already establishes direct binding
    for all feasible ordinary calls. Only the entry and declared callbacks
    need to be considered separately. -/
theorem Direct.reused {input : Checked} (run : input.prepareRoots root = .ok (p,[]))
    (entry : input.methods.lookup root = none)
    (callbacks : ∀ q ∈ p.procs, ∀ n ts, q.decl.callback = some (n,ts) → input.methods.lookup n = none) :
    Direct p root := by
  rw [Surface.RootSelection.cached_eq] at run
  obtain ⟨_,_,reuse_⟩ := reuse_of_unnamed ((Surface.RootSelection.singleton_iff input root).mpr run)
  obtain ⟨same,_,_,kept⟩ := KeyLower.sourceGraphWith_results reuse_
  have method : p.methods = input.methods := by rw [same]
  have absent (q : CheckedProc) (mem : q ∈ p.procs) n ts (site : q.Invokes n ts) : input.methods.lookup n = none := by
    rcases site with ⟨_,_,_,_,_,_,_,read⟩ | ⟨_,cb⟩
    · exact KeyLower.reusable_call (kept q mem).1 read
    exact callbacks q mem n ts cb
  have bound (n) (h : ReachesMethod p n) : input.methods.lookup n ≠ none := by
    induction h with
    | method entry =>
      intro none_
      rw [method] at entry
      have miss := List.lookup_eq_none_iff.mp none_ _ entry
      simp at miss
    | caller mem site _ ih => exact (ih (absent _ mem _ _ site)).elim
  exact fun h => bound _ h entry

private theorem trace_name (index : WorkerLookup.Exact p)
    (issued : p.callRestrictions [] policy = .ok r) (denied : policy.Excludes p n) (plain : Direct p n)
    (path : Path p r policy root req ps) (here : req.name = n) : ∃ d names why, Located p r policy root d names why := by
  have atName (q : CheckedProc) (mem : q ∈ p.procs) (i : ProcInstance) (eq : i.name = q.decl.name)
      (plain : Direct p q.decl.name) :
      p.findProc? (destination p i).name = some q := by
    have fixed : Direct p i.name := eq.symm ▸ plain
    rw [fixed.same,eq]
    exact index q mem
  induction denied generalizing req ps with
  | violation member invalid =>
    obtain ⟨issue,why⟩ := tested issued member
    cases issue with
    | none => exact (invalid ((CallPolicy.local_iff (Checked.restrictions_graph issued).2.1 why).mpr rfl)).elim
    | some => exact arrived path (atName _ member _ here plain) why
  | @caller q callee types member site denied ih =>
    obtain ⟨issue,why⟩ := tested issued member
    have body := atName q member req here plain
    cases issue with
    | some => exact arrived path body why
    | none =>
      let child := ProcInstance.ofCall callee types (q.decl.params.zip (destination p req).types)
      have use : Requested p (destination p req) child := ⟨q,body,callee,types,site,rfl⟩
      have fixed : Direct p child.name := plain.called member site
      exact ih fixed (.next path body why use (fixed.effect issued denied)) rfl
  | unbound reg | dispatch reg =>
    obtain ⟨_,mem,_⟩ := reg
    exact (plain (.method mem)).elim

theorem direct (plain : Direct p root.name) (index : WorkerLookup.Exact p)
    (selected : Workers p [root]) (issued : p.callRestrictions [] policy = .ok r)
    (denied : policy.Excludes p root.name) :
    ∃ d ps why, r.witness p policy root = .ok (some (d,ps,why)) ∧ Located p r policy root d ps why := by
  obtain ⟨pool,ran,_⟩ := selected
  have closure := covers ran
  have start : destination p root ∈ pool := by rw [plain.same]; exact closure.roots _ (by simp)
  rcases complete (inspectable closure issued) start with found | ⟨_,absent⟩
  · exact found
  obtain ⟨d,names,why,loc⟩ := trace_name index issued denied plain (Walk.root (root := root)) rfl
  exact (absent d names why loc).elim

theorem named (plain : p.methods = []) (index : WorkerLookup.Exact p)
    (selected : Workers p [root]) (issued : p.callRestrictions [] policy = .ok r)
    (denied : policy.Excludes p root.name) :
    ∃ d ps why, r.witness p policy root = .ok (some (d,ps,why)) ∧ Located p r policy root d ps why :=
  direct (Direct.empty plain) index selected issued denied

theorem Located.lookup (loc : Located p r policy root d ps why) : (p.findProc? d.name).map (·.decl) = some d := by
  obtain ⟨_,_,q,_,body,rfl,_⟩ := loc
  rw [(findDecl?_member body).2,body]
  rfl

end ViveProofs.Packages.Instances.Witness
