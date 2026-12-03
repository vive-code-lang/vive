-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Source
import Vive.Core.Check.CallBoundary
import Vive.Core.Check.ProcedureNames
import Vive.Core.Check.Visibility
import Vive.Core.Check.MethodNames

/-! Effective names and type parameter lists of exact implementation
    targets through source binding, worker expansion and publication. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Admission

private theorem concrete (t : ScopeTrace p mode {} none b)
    (resolved : b.sourceScope.resolve origin token = .ok d) (empty : d.params = []) :
    ConcreteName (relocate b d.name) b.source.procs := by
  apply t.retained
  have scope : t.localScope = b.scope := Except.ok.inj t.attach
  have source := t.source
  cases author : b.authored with
  | none =>
    simp only [author,Option.map_none,Option.getD_none,←scope] at source
    rw [source] at resolved
    exact ⟨d,(ProcedureScope.bind_lexical t.bind).resolves resolved,by simp [relocate,author],empty⟩
  | some a =>
    simp only [author,Option.map_some,Option.getD_some] at source
    rw [source] at resolved
    have split_ := t.split
    rw [author] at split_
    obtain ⟨lex,_,sub⟩ := ExclusiveSlices.lower_headers (lowerSlices_expanded split_) t.bind
    have member := lex.resolves resolved
    obtain ⟨v,hit,same⟩ := List.mem_map.mp (sub.subset (List.mem_map_of_mem member))
    obtain ⟨name,params⟩ := Prod.mk.inj same
    refine ⟨v,hit,?_,params.trans empty⟩
    simpa only [relocate,author,Option.elim_some,←scope] using name

private theorem tuple (hit : methods.target? n ts = some dest) : Published methods n (.tuple ts dest) := by
  unfold MethodTable.target? at hit
  cases row : methods.lookup n with
  | none => simp [row] at hit
  | some r =>
    simp only [row,Option.bind_some] at hit
    exact ⟨r,lookup_mem row,lookup_mem hit⟩

/-- The exact-tuple optimization calls a retained worker that takes
    no type arguments, including after scoped child splitting. -/
theorem bound_target (done : bindBodies p mode {} none = .ok b)
    (found : b.methods.target? name types = some dest) : ConcreteName dest b.source.procs := by
  obtain ⟨key,item,local_ | imported,_,eq⟩ := ((bound done).choices .nil).mp (tuple found)
  · obtain ⟨binding,_,m,q,h⟩ := local_
    have arity := h.frame.arity
    cases h.entry <;> try contradiction
    rename_i fixed simple
    have empty : q.params = [] := by simpa [fixed,simple] using arity
    cases eq
    obtain ⟨trace⟩ := scope_trace done
    exact concrete trace h.target empty
  · obtain ⟨_,m,_⟩ := imported
    contradiction

theorem produced_target {o : Origin} (ok : o.Produces raw mode excludes p)
    (hit : o.raw.methods.target? n ts = some dest) :
    ∃ q, p.findProc? dest = some q ∧ q.decl.params = [] := by
  obtain ⟨b,bound,source,_,methods,_⟩ := ok.bound
  rw [←methods] at hit
  obtain ⟨d,mem,name,closed⟩ := bound_target bound hit
  have found : Check.findProc o.source dest = .ok d := by
    simp only [Check.findProc,←source,←name,findDecl?_named (bound_unique bound) mem,Option.elim_some]
  obtain ⟨q,seen,head⟩ := ok.binds.find found
  exact ⟨q,seen,(congrArg Proc.params head).trans closed⟩

theorem checked_target (ok : check raw = .ok p) (hit : p.methods.target? n ts = some dest) :
    ∃ q, p.findProc? dest = some q ∧ q.decl.params = [] := by
  obtain ⟨_,run⟩ := check_bodies ok
  rw [run.image, Methods.inherit_methods, ByteLiterals.intern_methods] at hit
  exact produced_target run hit

end ViveProofs.Packages.Resolution
