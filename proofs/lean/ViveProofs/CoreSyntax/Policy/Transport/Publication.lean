-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Contract
import ViveProofs.Diagnostics.Sites.Path

/-! Each input of the closed body checker has a published procedure,
    with the same identity, the exact resolution result and the
    frame built from its candidate. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Admission
open Diagnostics.Sites (Path)
variable {o : Admission.Origin}

private theorem inspected (h : o.Produces src mode ex g) (member : d ∈ o.source.procs) :
    ∃ b, resolveBody o.source o.scope o.raw.methods d = .ok b ∧
      ∃ q ∈ o.raw.procs, o.batch.inspect ex (.ok (o.candidate b)) = .ok q := by
  let r := resolveBody o.source o.scope o.raw.methods d
  have present : r.map o.candidate ∈ o.batch.resolved := List.mem_map_of_mem (List.mem_map_of_mem member)
  obtain ⟨q,where_,ok⟩ := Result.mapM_keeps h.bodies present
  cases at_ : r <;> rw [at_] at ok
  · contradiction
  · exact ⟨_,at_,q,where_,ok⟩

private theorem exported (h : o.Produces src mode ex g) (member : q ∈ o.raw.procs) :
    ∃ out ∈ g.procs, undecorated out = undecorated q := by
  apply List.mem_map.mp
  rw [h.image,inherit_undecorated,intern_undecorated]
  exact List.mem_map_of_mem member

theorem published (h : o.Produces src mode ex g) (member : d ∈ o.source.procs) :
    ∃ b, resolveBody o.source o.scope o.raw.methods d = .ok b ∧ ∃ q ∈ g.procs, o.Frame q (o.candidate b) := by
  obtain ⟨b,ok,raw,member,done⟩ := inspected h member
  obtain ⟨q,pub,same⟩ := exported h member
  obtain ⟨decl,graph,flow⟩ := Bodies.inspection done
  have input := congrArg CheckedProc.decl same
  change beforePromising q.decl = beforePromising raw.decl at input
  rw [decl] at input
  refine ⟨b,ok,q,pub,input,(congrArg CheckedProc.graph same).trans graph,?_⟩
  have masks := congrArg (fun p : CheckedProc => (p.cleanup,p.occupancy,p.implicitForgets)) same
  change (q.cleanup,q.occupancy,q.implicitForgets) = (raw.cleanup,raw.occupancy,raw.implicitForgets) at masks
  have flags := congrArg (fun d : Proc => (d.nativeLeaf,d.isMethod)) input
  change (q.decl.nativeLeaf,q.decl.isMethod) = ((o.candidate b).decl.nativeLeaf,(o.candidate b).decl.isMethod) at flags
  rw [masks,(Prod.mk.inj flags).1,(Prod.mk.inj flags).2]
  exact flow

theorem identity {o : Admission.Origin} (s : Path o) (frame : o.Frame q s.candidate) :
    (q.decl.name,q.decl.origin,q.decl.params) = (s.input.name,s.input.origin,s.input.params) := by
  let info := fun d : Proc => (d.name,d.origin,d.params)
  have first := congrArg info frame.decl
  have next := Body.elaborate_contract s.placed (callees := o.batch.callees) (quiet := o.batch.withoutErr)
  have last := resolveBody_contract s.read
  have tail_ := congrArg info (next.trans last)
  simp only [declaredContract,s.interpreted,Bool.false_eq_true,if_false] at tail_
  exact first.trans tail_

theorem worker (h : o.Produces src mode ex g) (member : d ∈ o.source.procs)
    (interpreted : (d.nativeLeaf.isSome || d.isMethod) = false) :
    ∃ s : Path o, s.input = d ∧ ∃ q ∈ g.procs, o.Frame q s.candidate := by
  obtain ⟨b,ok,q,where_,frame⟩ := published h member
  simp only [resolveBody,interpreted,Bool.false_eq_true,if_false,pure_bind] at ok
  obtain ⟨sent,send,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨matched,results⟩,cases_,ok⟩ := Result.bind_ok ok
  obtain ⟨prepared,ready,ok⟩ := Result.bind_ok ok
  obtain ⟨code,ops,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  exact ⟨⟨d,member,interpreted,sent,send,matched,results,cases_,prepared,ready,code,ops⟩,rfl,q,where_,frame⟩

end ViveProofs.CoreSyntax.Policy.Transport
