-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bound.Publication
import Vive.Core.Check.Origin

/-! A retained worker is resolved in the actual binding scope.
    Its inspected declaration belongs to the raw checked program
    prior to constant interning and method promise decoration. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core Admission
open Prepared (Stages)
open Ebnf (Reference)

def Inspected (o : Origin) (b : Admission.Body) (q : CheckedProc) :=
  o.batch.inspect {} (.ok (b.elaborate o.batch.callees o.batch.withoutErr)) = .ok q

private theorem outcome {o : Origin} (run : o.Produces raw false {} checked) (mem : d ∈ o.source.procs) :
    ∃ b q, q ∈ o.raw.procs ∧ resolveBody o.source o.scope o.raw.methods d = .ok b ∧ Inspected o b q := by
  let read := resolveBody o.source o.scope o.raw.methods
  let elaborate := fun v : Result Admission.Body => v.map (Admission.Body.elaborate o.batch.callees o.batch.withoutErr)
  have here : elaborate (read d) ∈ o.batch.resolved :=
    List.mem_map_of_mem (f := elaborate) (List.mem_map_of_mem (f := read) mem)
  have all := Linked.mapped _ _ run.bodies
  obtain ⟨q,hit⟩ := all.1 _ here
  have ready := (all.2 q).mpr ⟨_,here,hit⟩
  cases h : read d with
  | error err =>
    rw [h] at hit
    contradiction
  | ok b =>
    rw [h] at hit
    exact ⟨b,q,ready,h,hit⟩

structure Selection (o : Origin) (d : Proc) where
  signature : Proc
  member : signature ∈ o.source.procs
  source : Installed d signature
  ready : Ready signature
  body : Admission.Body
  resolved : resolveBody o.source o.scope o.raw.methods signature = .ok body
  stages : Stages o.source o.scope o.raw.methods signature body
  output : CheckedProc
  inspected : Inspected o body output
  candidate : output ∈ o.raw.procs

theorem select {o : Origin} (run : o.Produces raw false {} checked) (mem : d ∈ raw.procs) (src : Ready d)
    (plain : d.byteMap = none) : Nonempty (Selection o d) := by
  obtain ⟨unit,bound,eq,_⟩ := run.bound
  obtain ⟨t⟩ := scope_trace bound
  obtain ⟨sig,hit,install,ready⟩ := published t mem src plain
  rw [eq] at hit
  obtain ⟨body,out,at_,resolve,inspection⟩ := outcome run hit
  obtain ⟨stages⟩ := Prepared.stages ready.regular resolve
  exact ⟨sig,hit,install,ready,body,resolve,stages,out,inspection,at_⟩

theorem Selection.rows {o : Origin} (s : Selection o d) (r : Reference md) (names : NominalNames o.source.records) :
    Prepared.Rows r.rules s.stages.input := s.stages.rows r names s.ready.context

end ViveProofs.CoreSyntax.StorageOp.Bound
