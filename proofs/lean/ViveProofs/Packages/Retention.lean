-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances

/-! Restricting a package to the workers selected for its native roots
    preserves the call graph when it preserves type arguments and bounds. -/
namespace ViveProofs.Packages.Instances
open Vive.Core

structure SameCalls (before after : CheckedProc) : Prop where
  name : after.decl.name = before.decl.name
  calls : after.callSites = before.callSites
  params : after.decl.params = before.decl.params
  bounds : Requirements.bounds after.decl = Requirements.bounds before.decl

theorem SameCalls.refl (a : CheckedProc) : SameCalls a a := ⟨rfl,rfl,rfl,rfl⟩

theorem SameCalls.trans (h : SameCalls a b) (k : SameCalls b c) : SameCalls a c :=
  ⟨k.name.trans h.name,k.calls.trans h.calls,k.params.trans h.params,k.bounds.trans h.bounds⟩

/-- Facts about the bodies retained in the order selected by the search. -/
structure Retained (p : Checked) (chosen : List ProcInstance) (bodies : List CheckedProc) : Prop where
  names : bodies.map (·.decl.name) = chosen.map (·.name)
  source : ∀ b ∈ bodies, ∃ a, p.procedure b.decl.name = .ok a ∧ SameCalls a b

theorem procedure_name {p : Checked} (h : p.procedure n = .ok q) : q.decl.name = n := by
  unfold Checked.procedure at h
  cases eq : p.findProc? n <;> simp only [eq,Option.elim_some,Option.elim_none,Except.ok.injEq,reduceCtorEq] at h
  subst q
  rw [Checked.findProc?_eq] at eq
  simpa using List.find?_some eq

theorem Retained.read {chosen : List ProcInstance}
    (h : chosen.mapM (p.procedure ·.name) = .ok bodies) : Retained p chosen bodies := by
  induction chosen generalizing bodies with
  | nil => cases h; constructor <;> simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y,found,rest⟩ := Result.bind_ok h
    obtain ⟨ys,more,done⟩ := Result.bind_ok rest
    cases done
    have same := procedure_name found
    refine ⟨by simp [same,(ih more).names],?_⟩
    rw [List.forall_mem_cons]
    exact ⟨⟨y,same ▸ found,SameCalls.refl _⟩,(ih more).source⟩

theorem Retained.map {modify : CheckedProc → CheckedProc} (r : Retained p chosen bodies)
    (h : ∀ a, SameCalls a (modify a)) : Retained p chosen (bodies.map modify) := by
  have same : (fun a => (modify a).decl.name) = fun a => a.decl.name := funext fun a => (h a).name
  refine ⟨by simpa [List.map_map,Function.comp_def,same] using r.names,?_⟩
  intro b m
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,got,sig⟩ := r.source q hq
  exact ⟨a,by rw [(h q).name,got],sig.trans (h q)⟩

private theorem lookup (r : Retained p chosen bodies) (m : i ∈ chosen) :
    ∃ a b, p.procedure i.name = .ok a ∧ ({p with procs := bodies} : Checked).procedure i.name = .ok b ∧
      SameCalls a b := by
  have hit : i.name ∈ bodies.map (·.decl.name) := r.names ▸ List.mem_map.mpr ⟨i,m,rfl⟩
  obtain ⟨q,hq,same⟩ := List.mem_map.mp hit
  cases found : bodies.find? (·.decl.name == i.name) with
  | none =>
    have := List.find?_eq_none.mp found q hq
    simp [same] at this
  | some b =>
    obtain ⟨a,got,sig⟩ := r.source b (List.mem_of_find?_eq_some found)
    have name : b.decl.name = i.name := by simpa using List.find?_some found
    refine ⟨a,b,name ▸ got,?_,sig⟩
    simp [Checked.procedure,Checked.findProc?_eq,found]

/-- Running the same search in the retained program recovers the
    entire selection in the same order. -/
theorem Retained.search (r : Retained p chosen bodies) (ran : p.instancesFrom roots = .ok chosen) :
    ({p with procs := bodies} : Checked).instancesFrom roots = .ok chosen := by
  refine transport ran ?_ ?_
  · intro i m
    obtain ⟨a,b,hit,got,sig⟩ := lookup r m
    exact ⟨a,b,hit,got,by unfold CheckedProc.calleesAt; rw [sig.calls,sig.params]⟩
  · intro x y picked m
    obtain ⟨a,b,hit,got,sig⟩ := lookup r m
    have same : ({p with procs := bodies} : Checked).checkMethodBounds x y = p.checkMethodBounds x y := by
      unfold Checked.checkMethodBounds
      split
      · simp only [got,hit,bind,Except.bind,Requirements.checkArguments,sig.bounds,sig.params]
      · rfl
    obtain ⟨_,selected,rest⟩ := Result.bind_ok picked
    obtain ⟨_,valid,done⟩ := Result.bind_ok rest
    cases done
    simp [Checked.selectMethod,selected,same,valid,bind,Except.bind,pure,Except.pure]

/-- The checked workers of the final graph are ordered exactly as its own
    concrete call search visits them, including generated helper bodies. -/
def Workers (graph : Checked) (roots : List ProcInstance) : Prop :=
  ∃ used, graph.instancesFrom roots = .ok used ∧ graph.procs.map (·.decl.name) = used.map (·.name)

theorem Workers.members (h : Workers graph roots) (n : String) :
    (∃ q ∈ graph.procs, q.decl.name = n) ↔ ∃ i, Needed graph roots i ∧ i.name = n := by
  obtain ⟨used,ran,names⟩ := h
  have exact_ := (instances_exact ran).2
  rw [←List.mem_map (f := fun q : CheckedProc => q.decl.name),names,List.mem_map]
  simp only [exact_]

theorem Retained.workers (r : Retained p chosen bodies) (ran : p.instancesFrom roots = .ok chosen) :
    Workers {p with procs := bodies} roots :=
  ⟨chosen,r.search ran,r.names⟩

end ViveProofs.Packages.Instances
