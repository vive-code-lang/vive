-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Ports.Inputs
import Vive.Core.KeyLower.Ports.Canonical
import Vive.Core.Check.Declared
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.ProcedureNames

/-! A concrete, local public declaration survives both initial admission and rechecking with its full wire signature. -/
namespace Vive.Core.KeyLower.Ports
open Result

open Check ExclusiveSlices

private def Kept (d : Proc) (ps : List Proc) := ∃ e ∈ ps, e = {d with body := e.body}

private theorem pushed (rows : Array Proc) (add : Proc)
    (ok : Kept d rows.toList ∨ add = {d with body := add.body}) : Kept d (rows.push add).toList := by
  rw [Array.push_toList]
  rcases ok with ⟨v,mem,eq⟩ | eq
  · exact ⟨v,List.mem_append.mpr (.inl mem),eq⟩
  · exact ⟨add,List.mem_append.mpr (.inr List.mem_cons_self),eq⟩

private theorem parallel_keeps (run : parallelProviders p headers = .ok q) (h : d ∈ p.procs) : Kept d q.procs := by
  simp only [parallelProviders,pure_bind] at run
  split at run <;> try {cases run; exact ⟨d,h,rfl⟩}
  split at run <;> try {cases run; exact ⟨d,h,rfl⟩}
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨⟨_,rows,added⟩,loop,run⟩ := bind_ok run
  cases run
  have old : Kept d rows.toList := by
    apply forIn_keeps loop (fun s => Kept d s.2.1.toList) (.inr h)
    intro x a b step
    split at step
    · cases step
      refine ⟨_,rfl,fun prev => pushed _ _ (prev.imp_right ?_)⟩
      intro eq; subst x; rfl
    obtain ⟨⟨_,_,_⟩,_,step⟩ := bind_ok step
    cases step
    refine ⟨_,rfl,fun prev => pushed _ _ (prev.imp_right ?_)⟩
    intro eq; subst x; rfl
  obtain ⟨v,mem,eq⟩ := old
  rw [Array.toList_append]
  exact ⟨v,List.mem_append.mpr (.inl mem),eq⟩

private theorem plain_group (h : lowerProc records scope ids edits n pairs bound d = .ok group)
    (plain : (children d).isEmpty) : Kept d group.members := by
  simp only [lowerProc,plain,↓reduceIte,pure_bind] at h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  exact ⟨_,List.mem_cons_self,rfl⟩

private theorem slice_keeps (run : ExclusiveSlices.lower p [] [] "" = .ok (g,ws,a,rs)) (h : d ∈ p.procs)
    (plain : (children d).isEmpty) : Kept d g.procs := by
  simp only [ExclusiveSlices.lower,pure_bind] at run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,groups,run⟩ := bind_ok run
    obtain ⟨w,mem,made⟩ := mapM_keeps groups h
    obtain ⟨out,hit,ok⟩ := plain_group made plain
    cases run
    exact ⟨out,List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,mem,hit⟩),ok⟩
  cases run
  exact ⟨d,h,rfl⟩

private theorem PublicAt.kept (ok : PublicAt name want d) (kept : Kept d qs) :
    ∃ q ∈ qs, PublicAt name want q := by
  obtain ⟨q,mem,shape⟩ := kept
  refine ⟨q,mem,?_⟩
  rw [shape]
  exact ⟨ok.eq,ok.params,ok.published,ok.leaf,ok.plain,ok.shape⟩

private theorem scope_keeps (done : ProcedureScope.bind ds stable = .ok scope)
    (hit : d ∈ ds) (published : d.isPrivate = false) : d ∈ scope.procs := by
  have ordered := ProcedureScope.bind_lexical done
  rw [ordered.ordered]
  exact List.mem_map.mpr ⟨d,hit,ordered.public_eq d hit published⟩

private theorem bound_name (done : Admission.bindBodies p mode {} none = .ok bound)
    (h : d ∈ p.procs) (ok : WillPublish name want mode d) : ∃ d ∈ bound.source.procs, PublicAt name want d := by
  obtain ⟨trace⟩ := Admission.scope_trace done
  obtain ⟨a,ha,ea⟩ := mapM_keeps trace.expand h
  obtain ⟨b,hb,ready⟩ := (ok a ea).kept (parallel_keeps trace.providers ha)
  have workers : ∃ d ∈ trace.lowered.procs, PublicAt name want d := by
    cases mode
    · exact ready.kept (slice_keeps trace.split hb ready.plain)
    rw [trace.rechecked.1]; exact ⟨b,hb,ready⟩
  obtain ⟨w,member,pub⟩ := workers
  obtain ⟨t,member,same⟩ := trace.published _ (scope_keeps trace.bind member pub.published) (.inr pub.params)
  refine ⟨t,member,?_⟩
  rw [same]
  exact ⟨pub.eq,pub.params,pub.published,pub.leaf,pub.plain,pub.shape⟩

private theorem declared_shape (rs : List Record) (d : Proc) :
    (Admission.declaredContract rs d).name = d.name ∧ (Admission.declaredContract rs d).params = d.params ∧
    (Admission.declaredContract rs d).nativeLeaf = d.nativeLeaf := by
  unfold Admission.declaredContract
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem issued {o : Admission.Origin} (ok : o.Produces src mode excluded p)
    (hit : d ∈ src.procs) (publish : WillPublish name want mode d) :
    ∃ q ∈ p.procs, q.decl.name = name ∧ q.decl.params = [] ∧ q.decl.nativeLeaf = none ∧ ports q.decl = want := by
  obtain ⟨_,run,same,_⟩ := ok.bound
  obtain ⟨raw,mem,layout⟩ := bound_name run hit publish
  rw [same] at mem
  have unique := declaration_slots_distinct ok.declarations mem
  rw [Proc.slots,List.map_append] at unique
  have expected := layout.shape (List.pairwise_append.mp unique).1
  have owned := List.mem_map_of_mem (f:=Admission.declaredContract src.records) mem
  rw [←ok.contracts] at owned
  obtain ⟨q,found,shape⟩ := List.mem_map.mp owned
  have props := declared_shape src.records raw
  rw [←shape] at props
  have wire := congrArg ports shape
  exact ⟨q,found,props.1.trans layout.eq,props.2.1.trans layout.params,props.2.2.trans layout.leaf,
    wire.trans ((declared_ports _ raw).trans expected)⟩

theorem admitted (done : check src = .ok p) (mem : d ∈ src.procs) (entry_ : Entry d) :
    ∃ q, p.findProc? d.name = some q ∧ q.decl.nativeLeaf = none ∧ ports q.decl = declaredPorts d := by
  obtain ⟨_,made⟩ := check_bodies done
  obtain ⟨q,inside,name,_,local_,layout⟩ := issued made mem (entry_.publish false)
  have found := findDecl?_named (check_unique done) inside
  rw [name] at found
  exact ⟨q,found,local_,layout⟩

end Vive.Core.KeyLower.Ports
