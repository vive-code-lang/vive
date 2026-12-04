-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Action
import ViveProofs.Optimization.Naming.Signatures
import ViveProofs.Optimization.Naming.Occupied
import ViveProofs.Typing.Producer.Assignment

/-! A fixed-input name implies an occupied frame slot throughout actual worklist propagation. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing
open ViveProofs.Typing.Producer
open ViveProofs.Typing.Vacancies (PrincipalFacts)
open Check.Flow.AccessFacts (Present)

private theorem source_visit (alloc : ViveProofs.Typing.Allocation.Allocates a b) (here : ProcFlow.Visited b pc) :
    ProcFlow.Visited a pc := by
  induction here with
  | entry => exact .entry
  | @edge pc ins dst prev hit move ih =>
    have eq := (alloc.successors pc).symm
    rw [hit] at eq
    obtain ⟨raw,found,same⟩ := Option.map_eq_some'.mp eq
    exact ih.edge found (by rw [same]; exact move)

variable {p : Checked} {plan : CallFrame.Plan} {c : Check.Flow.Config} {t : Check.Flow.Arrivals}
variable {q : CheckedProc} {facts : Facts} {i : Nat}
variable (made : Issued q c t) (links : Links p q c) (best : PrincipalFacts (env p q.decl plan) q.code facts)

include made links best in
theorem survives (marked : q.graph.fixedInputs[i]? = some true) :
    Preserved (env p q.decl plan) c.slots q.code facts (fun _ f => occupied f[i]!) := by
  let g := env p q.decl plan
  rw [made.built,input_iff] at marked
  obtain ⟨_,init,all⟩ := marked
  have size : i < q.decl.slots.length := by
    obtain ⟨_,hit,_⟩ := Option.map_eq_some'.mp init
    exact (List.getElem?_eq_some_iff.mp hit).1
  have inside : i < c.slots.size := by
    rw [←(made.aligned (p:=p) (plan:=plan)).width]
    exact size
  have scope : Bound (signatures c.scope.program.procs) g := fun _ _ hit => bound made.unique links.calls links.inputs hit
  refine ⟨initially init,fun left right l r pick => merged inside left right l r pick,?_⟩
  intro pc pt ins _ active live fetch k out next
  have visit := source_visit made.graph (PrincipalFacts.visited best (Array.getElem?_eq_some_iff.mp fetch).1 active)
  have advance_ {op y n} (hit : q.code[pc]? = some (.step op y n)) (side : Bool) :
      occupied (advance g pt op side).frame[i]! := by
    obtain ⟨r,eq⟩ := made.graph pc
    obtain ⟨raw,origin,rfl⟩ := ReadMap.original eq hit
    have same := (all pc _ visit origin).result (f:=retire g pt.frame (r.operation raw)) (ok:=side) scope size r
    change occupied (result g (retire g pt.frame (r.operation raw)) (r.operation raw) side)[i]! = true
    change (result g _ _ side)[i]? = _ at same
    simpa only [getElem!_def,same] using retired g pt.frame (r.operation raw) i live
  cases next <;> first | exact live | exact advance_ fetch _

include made links best in
/-- The SSA builder's own fixed-input flag certifies the presence of
    that home at every feasible site in the source-checking worklist. -/
theorem resident (ok : FormedBody p q plan) (marked : q.graph.fixedInputs[i]? = some true) (at_ : t pc = some row) :
    occupied row.live[i]! :=
  ((ok.closedWith made links best (survives made links best marked)).1 pc row at_).2

include made links best in
theorem ready (ok : FormedBody p q plan) (marked : q.graph.fixedInputs[i]? = some true) (at_ : t pc = some row) :
    Present (retire (env p q.decl plan) row.live op) i true :=
  (present _).mp (retired _ _ op i (resident made links best ok marked at_))

include made links best in
theorem recorded (ok : FormedBody p q plan) (marked : q.graph.fixedInputs[i]? = some true) (at_ : t pc = some row) :
    q.occupiedAt pc i := by
  have valid := (ok.closed made links best).1 pc row at_
  rw [(made.masks valid.bound at_).occupied]
  exact resident made links best ok marked at_

end ViveProofs.Optimization.Naming
