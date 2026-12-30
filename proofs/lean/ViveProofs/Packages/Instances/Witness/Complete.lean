-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances.Witness
import Vive.Analysis.Unseen
import ViveProofs.Packages.Instances.Dispatch

/-! Completing the diagnostic search on a closed graph of instances. -/
namespace ViveProofs.Packages.Instances.Witness
open Vive.Core Vive.Analysis

def Inspectable (p : Checked) (r : CallRestrictions) (policy : CallPolicy) (pool : List ProcInstance) :=
  ∀ i ∈ pool, ∃ q issue cs, p.findProc? i.name = some q ∧ q.violation? policy r.nativeTypes = .ok issue ∧
    q.calleesAt i.types = .ok cs ∧ ∀ child ∈ cs, destination p child ∈ pool

private def Clean (p : Checked) (r : CallRestrictions) (policy : CallPolicy) (after : Std.HashSet ProcInstance)
    (i : ProcInstance) :=
  ∃ q, p.findProc? i.name = some q ∧ q.violation? policy r.nativeTypes = .ok none ∧
    ∀ child, Requested p i child → r.callEffect child.name child.types = .excluded → destination p child ∈ after

private structure Exhausted (p : Checked) (r : CallRestrictions) (policy : CallPolicy)
    (todo : CallRestrictions.Pending) (seen after : Std.HashSet ProcInstance) : Prop where
  prior : ∀ i ∈ seen, i ∈ after
  queued : ∀ pair ∈ todo, destination p pair.1 ∈ after
  clean : ∀ i ∈ after, i ∉ seen → Clean p r policy after i

private theorem search_done (ready : Inspectable p r policy pool) (todo : CallRestrictions.Pending)
    (seen : Std.HashSet ProcInstance) (queued : ∀ pair ∈ todo, destination p pair.1 ∈ pool) :
    (∃ w, r.search p.methods policy p.proceduresByName todo seen = some (.ok w)) ∨
      (r.search p.methods policy p.proceduresByName todo seen = none ∧ ∃ after, Exhausted p r policy todo seen after) := by
  cases todo with
  | nil =>
    rw [CallRestrictions.search]
    exact .inr ⟨rfl,seen,fun _ h => h,by simp,fun _ m n => (n m).elim⟩
  | cons x rest =>
    obtain ⟨req,parents⟩ := x
    let i := destination p req
    have here : i ∈ pool := queued _ List.mem_cons_self
    have tail : ∀ pair ∈ rest, destination p pair.1 ∈ pool := fun pair m => queued pair (List.mem_cons_of_mem _ m)
    rw [CallRestrictions.search]
    by_cases visited : seen.contains i
    · simp only [show seen.contains ((p.methods.select req).toOption.getD req) = true from visited,if_true]
      rcases search_done ready rest seen tail with found | ⟨missing,after,h⟩
      · exact .inl found
      refine .inr ⟨missing,after,h.prior,?_,h.clean⟩
      simpa only [List.forall_mem_cons] using And.intro (h.prior i (Std.HashSet.mem_iff_contains.mpr visited)) h.queued
    obtain ⟨q,issue,cs,body,why,targets,closed⟩ := ready _ here
    have fetch : p.proceduresByName[((p.methods.select req).toOption.getD req).name]? = some q := by
      rw [Typing.Contracts.indexed]; exact body
    simp only [show ¬seen.contains ((p.methods.select req).toOption.getD req) from visited,if_false,fetch,why]
    cases issue with
    | some reason => exact .inl ⟨_,rfl⟩
    | none =>
      let next := r.advance q i parents cs rest
      have queued' : ∀ pair ∈ next, destination p pair.1 ∈ pool := by
        intro pair m
        rw [show next = _ from advance_eq ..,List.mem_append] at m
        rcases m with new | old
        · obtain ⟨j,h,rfl⟩ := List.mem_map.mp new
          exact closed j (List.mem_filter.mp h).1
        exact tail pair old
      simp only [show q.calleesAt ((p.methods.select req).toOption.getD req).types = .ok cs from targets]
      rcases search_done ready next (seen.insert i) queued' with found | ⟨missing,after,h⟩
      · exact .inl found
      have now := h.prior i (by simp)
      refine .inr ⟨missing,after,fun j m => h.prior j (by simp [m]),?_,?_⟩
      · intro pair m
        rcases List.mem_cons.mp m with rfl | old
        · exact now
        exact h.queued pair (by simp [next,advance_eq,old])
      intro j m fresh
      by_cases eq : i = j
      · subst j
        refine ⟨q,body,why,?_⟩
        intro child used denied
        obtain ⟨q',body',use⟩ := used
        cases Option.some.inj (body'.symm.trans body)
        have mem := (CheckedProc.calleesAt_iff targets).mpr use
        apply h.queued (child,⟨q,i,child⟩::parents)
        rw [show next = _ from advance_eq ..,List.mem_append]
        exact .inl (List.mem_map.mpr ⟨child,List.mem_filter.mpr ⟨mem,by rw [denied]; rfl⟩,rfl⟩)
      exact h.clean j m (by simp [eq,fresh])
termination_by ((unseen pool seen).length,todo.length)
decreasing_by
  · exact Prod.Lex.right _ (by subst_vars; simp)
  · exact Prod.Lex.left _ _ (unseen_insert_lt here visited)

private theorem Exhausted.path (done : Exhausted p r policy [(root,[])] {} after)
    (path : Path p r policy root req route) : destination p req ∈ after := by
  induction path with
  | root => exact done.queued (root,[]) List.mem_cons_self
  | next _ _ _ used denied ih =>
    obtain ⟨_,_,_,step⟩ := done.clean _ ih (by simp)
    exact step _ used denied

private theorem Exhausted.absent (done : Exhausted p r policy [(root,[])] {} after)
    (hit : Located p r policy root d ps why) : False := by
  obtain ⟨_,_,q,path,body,_,_,reason,_⟩ := hit
  obtain ⟨q',body',clear,_⟩ := done.clean _ (done.path path) (by simp)
  cases Option.some.inj (body'.symm.trans body)
  rw [clear] at reason
  cases reason

/-- On a finite closed instance graph the search gives a located issue or
    exhausts all excluded routes, including routes that revisit a tuple. -/
theorem complete (ready : Inspectable p r policy pool) (mem : destination p root ∈ pool) :
    (∃ d ps why, r.witness p policy root = .ok (some (d,ps,why)) ∧ Located p r policy root d ps why) ∨
    (r.witness p policy root = .ok none ∧ ∀ d ps why, ¬ Located p r policy root d ps why) := by
  rcases search_done ready [(root,[])] {} (by simpa) with ⟨⟨d,ps,why⟩,found⟩ | ⟨missing,after,h⟩
  · have run : r.witness p policy root = .ok (some (CallRestrictions.Diagnostic.witness (d,ps,why))) := by
      rw [CallRestrictions.witness,CallRestrictions.diagnostic,found]; rfl
    exact .inl ⟨d,_,why,run,located run⟩
  exact .inr ⟨by rw [CallRestrictions.witness,CallRestrictions.diagnostic,missing]; rfl, fun _ _ _ => h.absent⟩

private theorem collected {native : CallPolicy.Storage.Index} (hit : CallPolicy.collectBodies policy native qs direct edges = .ok g)
    (mem : q ∈ qs) : ∃ issue, q.violation? policy native = .ok issue := by
  induction qs generalizing direct edges with
  | nil => cases mem
  | cons x xs ih =>
    rw [CallPolicy.collectBodies_cons] at hit
    obtain ⟨_,read,hit⟩ := Result.bind_ok hit
    obtain ⟨_,_,more⟩ := Result.bind_ok hit
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,read⟩
    exact ih more tail

theorem tested {p : Checked} (issued : p.callRestrictions instances policy = .ok r) (member : q ∈ p.procs) :
    ∃ issue, q.violation? policy r.nativeTypes = .ok issue := by
  obtain ⟨_,_,_,run,_⟩ := Checked.restrictions_graph issued
  exact collected run member

theorem selected (sel : p.selectMethod req = .ok i) : destination p req = i := by
  unfold destination
  rw [Resolution.requested sel]; rfl

theorem inspectable (closed : Covers p roots pool) (issued : p.callRestrictions instances policy = .ok r) :
    Inspectable p r policy pool := by
  intro i mem
  have ready := closed.resolved i mem
  obtain ⟨q,cs,body,targets,uses⟩ := ready.sites
  rw [Checked.findProc?_eq] at body
  obtain ⟨_,read⟩ := tested issued (List.mem_of_find?_eq_some body)
  refine ⟨q,_,cs,by simpa using body,read,targets,?_⟩
  intro child used
  have request := (uses child).mp used
  obtain ⟨j,sel⟩ := ready.2 child request
  rw [selected sel]
  exact closed.closed i mem j ⟨child,request,sel⟩

/-- Instantiation provides the finite closure. Issuing restrictions
    establishes that each local policy test is defined. -/
theorem exhaustive {p : Checked} (chosen : p.instancesFrom roots = .ok instances)
    (issued : p.callRestrictions instances policy = .ok r)
    (sel : p.selectMethod root = .ok i) (member : i ∈ instances) :
    (∃ d ps why, r.witness p policy root = .ok (some (d,ps,why)) ∧ Located p r policy root d ps why) ∨
    (r.witness p policy root = .ok none ∧ ∀ d ps why, ¬ Located p r policy root d ps why) :=
  complete (inspectable (covers chosen) issued) (by rw [selected sel]; exact member)

end ViveProofs.Packages.Instances.Witness
