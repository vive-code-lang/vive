-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Indices
import Vive.Core.SourceScope.Visibility
import Vive.Core.Check.CallTyping.Publication
import ViveProofs.Diagnostics.Sites.Path

/-! Calls stored by elaboration use the selected type arguments and
    operand positions of the final public worker frame. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing Vive.Core.Check Diagnostics.Sites

private def interface (d : Proc) := (d.layoutSite,d.params,Homes.cells d)

private theorem projected (d : Proc) : interface (Signature.frame d) = interface d := by
  simp only [interface,Homes.cells,Proc.slots,Signature.frame,Admission.contract,List.map_append,List.map_map,Function.comp_def]
  rfl

private theorem resolver (s : Path o) : interface s.resolver.decl = interface (expandRefusals (o.scope.apply s.prepared).decl) := by
  simp only [Path.resolver,Admission.resolution,interface,Homes.cells,Proc.slots,List.map_append,List.map_map,Function.comp_def]
  rfl

private theorem prepared_header {o : Admission.Origin} (s : Path o) (f : o.Frame q s.candidate) :
    interface q.decl = interface s.prepared.decl := by
  have h := congrArg interface f.signature_frame
  simp only [projected] at h
  have pl := congrArg interface (Admission.placed_frame (d := s.resolver.decl)
    (plan := s.prepared.places) (scope := o.scope) (code := s.code))
  have ex := congrArg interface (Admission.expanded_frame (d := (o.scope.apply s.prepared).decl))
  have project (d : Proc) : interface (Admission.frameContract d) = interface d := by
    simp only [interface, Proc.layoutSite, Homes.cells, Proc.slots, Admission.frameContract, Admission.contract]
  simp only [project] at pl ex
  change interface s.placed.decl = interface s.resolver.decl at pl
  change interface (expandRefusals (o.scope.apply s.prepared).decl) = interface s.prepared.decl at ex
  exact h.trans (pl.trans ((resolver s).trans ex))

/-- Every invocation held by the actual producer carries a derivation
    of its lexical application against the final caller's physical
    slots, including the dispatch choice and all operand bounds. -/
theorem prepared_origin {o : Admission.Origin} (made : o.Produces input mode excluded c)
    (s : Path o) (f : o.Frame q s.candidate) (hit : s.prepared.callAt pc = some (op,edge)) :
    CallTyping.Origin o.source o.scope o.raw.methods (env c q.decl plan) op := by
  have h := CallTyping.prepared s.prepare (CallTyping.originals s.match_) hit
  obtain ⟨origin,rest⟩ := Prod.mk.inj (prepared_header s f)
  obtain ⟨params,cells⟩ := Prod.mk.inj rest
  have rs : o.raw.records = c.records := by rw [made.image,Methods.inherit_records,ByteLiterals.intern_records]
  have lookup := declaration_lookup made.declarations
  rw [rs] at lookup
  apply h.origin (g := env c q.decl plan) _ lookup.symm origin.symm params.symm
  simpa [Homes.frame,env] using (cells.symm ▸ (show Homes.cells q.decl <+: Homes.cells q.decl by simp))

private theorem destination {o : Admission.Origin} (made : o.Produces input mode excluded p)
    (found : o.scope.names.resolve origin token = .ok req)
    (choice : CallTyping.Destination o.source ms req rs f ts) :
    ∃ q, p.findProc? f.name = some q ∧ CallTyping.header f = CallTyping.header q.decl := by
  cases choice with
  | direct ordinary _ => exact CallTyping.ordinary_target made found ordinary
  | concrete _ read _ => exact CallTyping.emitted_target made read

/-- Call operands, including both coordinates of every byte window,
    are well-typed in the final physical frame. The target in the
    public lookup is the one named by the actual issued operation. -/
theorem prepared_call {o : Admission.Origin} (made : o.Produces input mode excluded c)
    (s : Path o) (f : o.Frame q s.candidate) (hit : s.prepared.callAt pc = some (op,edge)) :
    HasOperands (env c q.decl plan) op := by
  obtain ⟨⟨_,_,_,_,_,_,_,read,target,rfl,app,_⟩,indices⟩ := prepared_origin (plan := plan) made s f hit
  obtain ⟨_,read⟩ := ProcedureScope.resolveCall_origin read
  obtain ⟨callee,found,agree⟩ := destination made read target
  apply OperandScope.operands _ indices
  exact ⟨callee.decl,by simp only [env,found]; rfl,CallTyping.transfer agree app⟩

end ViveProofs.Typing.Producer
