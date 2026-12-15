-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Implementations
import ViveProofs.Effects.Package.Labels

/-! A successful implementation claim selects a header at the authored
    site and preserves its physical frame up to a single relabeling. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package
open Vive.Surface.Frame.Logical (Header)
open Vive.Source (Procedure)
open Vive.Core.Result (bind_ok)

theorem claimed {claim : Claim} {header body : Header} {p : Procedure}
    (declared : header.declaration.procedure = some p)
    (hit : claim.bind header file site = .ok body) :
    (p.frame.formals.filter fun f => claim.raw || f.live).length = claim.actuals.length ∧
    ∃ rename : String → String,
      body.declaration.header.file = some file ∧ body.declaration.header.number = site.number ∧
      body.declaration.sourceSlots =
        ((p.frame.formals.filter fun f => claim.raw || f.live).filterMap fun f =>
          if rename f.name == f.name then none else some (rename f.name,f.name)) ∧
      body.declaration.procedure = some {p with frame := p.frame.relabel rename} ∧
      body.inputs.filterMap (·.opening?) = (header.inputs.filterMap fun formal =>
        formal.opening?.map fun b => {b with target.text := rename formal.name}) ∧
      body.failure = header.failure.map rename ∧
      body.expression = claim.expression ∧ body.qualifier = site.qualifier ∧
      body.headers = {site.headers with defaults := site.headers.defaults.bindParams header.headers.defaults.parameters} ∧
      body.declaration.header.words =
        (if header.declaration.isPrivate then header.declaration.words else header.declaration.header.words) ∧
      body.declaration.wordArithmetic =
        (if claim.raw then none else some (header.declaration.wordArithmetic.getD header.arithmetic)) := by
  unfold Claim.bind at hit
  dsimp only at hit
  rw [declared] at hit
  split at hit
  · rename_i arity
    refine ⟨eq_of_beq arity,?_⟩
    obtain ⟨_,_,hit⟩ := bind_ok hit
    obtain ⟨names,_,hit⟩ := bind_ok hit
    obtain ⟨_,_,hit⟩ := bind_ok hit
    cases hit
    refine ⟨fun n => names.getD n n,?_⟩
    simp only [List.filterMap_map]
    repeat' constructor
  · cases hit

theorem permissions {claim : Claim} {header body : Header} {p : Procedure}
    (declared : header.declaration.procedure = some p)
    (hit : claim.bind header file site = .ok body) :
    ∃ q, body.declaration.procedure = some q ∧
      q.frame.formals.map (fun f => (f.live,f.mode,f.brand)) =
        p.frame.formals.map (fun f => (f.live,f.mode,f.brand)) ∧
      q.frame.spawn? = p.frame.spawn? ∧ q.frame.member = p.frame.member := by
  obtain ⟨_,rename,_,_,_,frame,_⟩ := claimed declared hit
  exact ⟨_,frame,relabel_access p.frame rename,rfl,rfl⟩

end ViveProofs.Effects.Package
