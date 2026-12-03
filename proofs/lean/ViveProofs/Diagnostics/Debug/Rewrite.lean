-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Pipeline

/-! VC-018. Local optimizer passes rewrite an instruction graph at
    the existing PC positions. The declaration includes the source
    spelling and body rows consumed later by the debug emitter. -/
namespace ViveProofs.Diagnostics.Debug.Rewrite
open Vive.Core Optimizer

theorem propagated (q : CheckedProc) (inputs : InputPlan) :
    (constants q inputs).decl = q.decl := by
  unfold constants
  cases WordPropagation.analyze q inputs with
  | none => rfl
  | some p => exact p.materialize_decl inputs

theorem borrowed (q : CheckedProc) (inputs : InputPlan) :
    (Borrows.lower q inputs).decl = q.decl := by
  unfold Borrows.lower
  dsimp only [Id.run,bind,pure,Id.instMonad]
  split <;> first | rfl | (split <;> rfl)

theorem lowered (q : CheckedProc) (inputs : InputPlan) (eff : EffectPlan) :
    (lowerAccesses q inputs eff).decl = q.decl := by
  unfold lowerAccesses
  dsimp only [Id.run,bind,pure,Id.instMonad]
  split <;> try rfl
  split <;> first | rfl | (split <;> rfl)

theorem pruned (ran : prune q = .ok out) : out.decl = q.decl := by
  unfold prune at ran
  split at ran
  · cases ran; rfl
  simp only [pure_bind] at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  cases Except.ok.inj ran
  split <;> rfl

theorem accesses (ran : simplifyAccesses q inputs eff = .ok out) : out.decl = q.decl := by
  unfold simplifyAccesses at ran
  dsimp only at ran
  split at ran <;> simp only [pure_bind,bind_pure] at ran
  · obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    rw [pruned ran]
    split <;> rfl
  · exact pruned ran

theorem declaration (ran : rewriteThrough q inputs eff opts stage = .ok out) : out.decl = q.decl := by
  let b := if opts.borrows then Borrows.lower q inputs else q
  have hb : b.decl = q.decl := by unfold b; split <;> simp only [borrowed]
  let c := if opts.constants then constants b inputs else b
  have hc : c.decl = q.decl := by unfold c; split <;> simp only [propagated,hb]
  change (if stage == .input then pure q else if stage == .borrows then pure b else
    if stage == .constants then pure c else
    if opts.accesses then simplifyAccesses (lowerAccesses c inputs eff) inputs eff else prune c) = _ at ran
  split at ran
  · cases ran; rfl
  split at ran
  · rw [← Except.ok.inj ran,hb]
  split at ran
  · rw [← Except.ok.inj ran,hc]
  split at ran
  · rw [accesses ran,lowered,hc]
  · exact (pruned ran).trans hc

end ViveProofs.Diagnostics.Debug.Rewrite
