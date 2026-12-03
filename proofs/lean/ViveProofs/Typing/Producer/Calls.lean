-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Indices
import ViveProofs.Diagnostics.Sites.Path

/-! Calls stored by elaboration use the selected type arguments and
    operand positions of the final public worker frame. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing Vive.Core.Check Diagnostics.Sites

private def interface (d : Proc) := (d.origin,d.params,Homes.cells d)

private theorem projected (d : Proc) : interface (Signature.frame d) = interface d := by
  simp only [interface,Homes.cells,Proc.slots,Signature.frame,Admission.contract,List.map_append,List.map_map,Function.comp_def]
  rfl

private theorem resolver (s : Path o) : interface s.resolver.decl = interface (expandRefusals s.prepared.decl) := by
  simp only [Path.resolver,Admission.resolution,interface,Homes.cells,Proc.slots,List.map_append,List.map_map,Function.comp_def]
  rfl

private theorem prepared_header {o : Admission.Origin} (s : Path o) (f : o.Frame q s.candidate) :
    interface q.decl = interface s.prepared.decl := by
  have h := congrArg interface f.signature_frame
  simp only [projected] at h
  have pl := congrArg interface (Admission.placed_frame (d := s.resolver.decl)
    (plan := s.prepared.places) (scope := o.scope) (code := s.code))
  have ex := congrArg interface (Admission.expanded_frame (d := s.prepared.decl))
  exact h.trans (pl.trans ((resolver s).trans ex))

/-- Every invocation held by the actual producer carries a derivation
    of its lexical application against the final caller's physical
    slots, including the dispatch choice and all operand bounds. -/
theorem prepared_origin {o : Admission.Origin} (made : o.Produces input mode excluded c)
    (s : Path o) (f : o.Frame q s.candidate) (hit : s.prepared.callAt pc = some (op,edge)) :
    CallTyping.Origin o.scope o.raw.methods (env c q.decl plan) op := by
  have h := CallTyping.prepared s.prepare (CallTyping.originals s.match_) hit
  obtain ⟨origin,rest⟩ := Prod.mk.inj (prepared_header s f)
  obtain ⟨params,cells⟩ := Prod.mk.inj rest
  have rs : o.raw.records = c.records := by rw [made.image,Methods.inherit_records,ByteLiterals.intern_records]
  have lookup := declaration_lookup made.declarations
  rw [rs] at lookup
  apply h.origin (g := env c q.decl plan) _ lookup.symm origin.symm params.symm
  simpa [Homes.frame,env] using (cells.symm ▸ (show Homes.cells q.decl <+: Homes.cells q.decl by simp))

end ViveProofs.Typing.Producer
