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

private theorem base_header (t : ScopeTrace p mode {} none b)
    (resolved : b.sourceScope.resolveBinding origin token issuer = .ok d) :
    ∃ x ∈ t.localScope.procs, x.name = relocate b d.name ∧ x.params = d.params := by
  have scope : t.localScope = b.scope := Except.ok.inj t.attach
  have source := t.source
  cases author : b.authored with
  | none =>
    simp only [author,Option.map_none,Option.getD_none,←scope] at source
    rw [source] at resolved
    exact ⟨d,(ProcedureScope.bind_lexical t.bind).resolvesBinding resolved,by simp [relocate,author],rfl⟩
  | some a =>
    simp only [author,Option.map_some,Option.getD_some] at source
    rw [source] at resolved
    have split_ := t.split
    rw [author] at split_
    obtain ⟨lex,_,sub⟩ := ExclusiveSlices.lower_headers (lowerSlices_expanded split_) t.bind
    have member := lex.resolvesBinding resolved
    obtain ⟨v,hit,same⟩ := List.mem_map.mp (sub.subset (List.mem_map_of_mem member))
    obtain ⟨name,params⟩ := Prod.mk.inj same
    refine ⟨v,hit,?_,params⟩
    simpa only [relocate,author,Option.elim_some,←scope] using name

private theorem concrete (t : ScopeTrace p mode {} none b)
    (resolved : b.sourceScope.resolveBinding origin token issuer = .ok d) (empty : d.params = []) :
    ConcreteName (relocate b d.name) b.source.procs := by
  obtain ⟨x,hit,id_,ps⟩ := base_header t resolved
  exact t.retained _ ⟨x,hit,id_,ps.trans empty⟩

theorem retained_parameters {o : Origin} (ok : o.Produces raw mode excludes p)
    (scope : ScopeTrace raw mode {} none b) (source : b.source = o.source)
    (resolved : b.sourceScope.resolveBinding from_ token issuer = .ok d)
    (found : p.findProc? (relocate b d.name) = some q) : q.decl.params = d.params := by
  obtain ⟨u,member,name,ps⟩ := base_header scope resolved
  obtain ⟨hit,key⟩ := findDecl?_member found
  have visible := List.mem_map_of_mem (f := fun q : CheckedProc => Admission.contract q.decl) hit
  rw [ok.contracts,←source] at visible
  obtain ⟨decl,md,e⟩ := List.mem_map.mp visible
  have props := congrArg (fun v : Proc => (v.name,v.params)) e
  simp only [Admission.declaredContract] at props
  have same : decl.name = q.decl.name ∧ decl.params = q.decl.params := by
    split at props <;> exact Prod.mk.inj props
  have eq : decl.name = u.name := same.1.trans (key.trans name.symm)
  have well := ProcedureScope.bind_wellNamed scope.bind
  obtain ⟨parent,mparent,issued⟩ := scope.owned md
  cases issued with
  | ordinary _ shape =>
    have atName : parent.name = u.name := by rw [shape] at eq; exact eq
    have first := findDecl?_named well.unique mparent
    rw [atName,findDecl?_named well.unique member] at first
    rw [shape] at same
    change _ ∧ parent.params = q.decl.params at same
    rw [←same.2,←Option.some.inj first,ps]
  | family _ _ made chosen =>
    obtain ⟨_,_,_,_,rfl,a,c⟩ := FloatFamilies.materialized _ _ _ made
    have m := well.reserved _ (List.mem_map_of_mem (f := Proc.name) member)
    have fresh := fresh_widths made
    have s : scope.localScope = b.scope := Except.ok.inj scope.attach
    rw [←s] at fresh
    rw [←eq] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at chosen
    rcases chosen with rfl|rfl
    · exact (fresh .binary32 (a.instanceName ▸ m)).elim
    · exact (fresh .binary64 (c.instanceName ▸ m)).elim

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
