-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Rewrite

/-! VC-018. Local optimizer passes rewrite an instruction graph at
    the existing PC positions. The declaration includes the source
    spelling and body rows consumed later by the debug emitter. -/
namespace ViveProofs.Diagnostics.Debug.Rewrite
open Vive.Core Optimizer

structure Preserves (q w : CheckedProc) : Prop where
  decl : w.decl = q.decl
  graph : w.graph.From q.graph

theorem Preserves.self : Preserves q q := ⟨rfl,.self⟩
theorem Preserves.built (q : CheckedProc) (code : Array Instr) (inputs : String → List Nat) :
    Preserves q (q.withCode code inputs) := ⟨rfl,.built _ _ _ _⟩
theorem Preserves.trans (u : Preserves p q) (v : Preserves q w) : Preserves p w := ⟨v.decl.trans u.decl,u.graph.trans v.graph⟩

theorem Preserves.propagated (q : CheckedProc) (inputs : InputPlan) : Preserves q (constants q inputs stable) := by
  unfold constants
  cases WordPropagation.analyze q inputs (stable? := stable) with
  | none => exact .self
  | some p => exact ⟨p.materialize_decl inputs,p.materialize_graph inputs⟩

theorem Preserves.borrowed (q : CheckedProc) (inputs : InputPlan) : Preserves q (Borrows.lower q inputs reads stable) := by
  unfold Borrows.lower
  dsimp only [Id.run,bind,pure,Id.instMonad]
  repeat' first | exact .self | exact .built _ _ _ | split

theorem Preserves.lowered (q : CheckedProc) (inputs : InputPlan) (eff : EffectPlan) :
    Preserves q (lowerAccesses q inputs eff) := by
  unfold lowerAccesses
  dsimp only [Id.run,bind,pure,Id.instMonad]
  repeat' first | exact .self | exact .built _ _ _ | split

theorem Preserves.pruned (ran : prune q = .ok out) : Preserves q out := by
  unfold prune at ran
  split at ran
  · cases ran; exact .self
  simp only [pure_bind] at ran
  obtain ⟨flow,_,ran⟩ := Result.bind_ok ran
  cases Except.ok.inj ran
  cases refuseDead? q.code flow
  · exact .self
  · exact .built _ _ _

theorem Preserves.accesses (ran : simplifyAccesses q inputs eff = .ok out) : Preserves q out := by
  unfold simplifyAccesses at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  dsimp only at ran
  split at ran <;> simp only [pure_bind,bind_pure] at ran
  · obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    split at ran
    · obtain ⟨_,_,ran⟩ := Result.bind_ok ran
      cases Except.ok.inj ran
      exact .built _ _ _
    · exact .pruned ran
  · exact .pruned ran

theorem Preserves.cells (q : CheckedProc) (inputs : InputPlan) :
    Preserves q (FixedScalars.lower q (inputs.getD · [])) := by
  unfold FixedScalars.lower
  dsimp only [Id.run,bind,pure,Id.instMonad]
  repeat' first | exact .self | exact ⟨rfl,.built _ _ _ _⟩ | split

theorem Preserves.predicates (q : CheckedProc) (retained : String → List Nat) :
    Preserves q (PredicateBranches.lower q retained) := by
  unfold PredicateBranches.lower
  dsimp only [Id.run,bind,pure,Id.instMonad]
  repeat' first | exact .self | exact .built _ _ _ | split

theorem Preserves.rewrite (ran : rewriteThrough q inputs eff opts stage = .ok out) : Preserves q out := by
  let stable := eff.stableFields? q.decl.name
  let b := if opts.borrows then Borrows.lower q inputs (fun name => eff.summary name) stable else q
  have hb : Preserves q b := by unfold b; split <;> first | exact .borrowed _ _ | exact .self
  let c := if opts.constants then PredicateBranches.lower (constants b inputs stable) (inputs.getD · []) else b
  have hc : Preserves q c := by
    unfold c
    split
    · exact (hb.trans (.propagated _ _)).trans (.predicates _ _)
    · exact hb
  change (if stage == .input then pure q else if stage == .borrows then pure b else
    if stage == .constants then pure c else
    if opts.accesses then simplifyAccesses (lowerAccesses (FixedScalars.lower c (inputs.getD · [])) inputs eff) inputs eff else prune c) = _ at ran
  split at ran
  · cases ran; exact .self
  split at ran
  · rw [← Except.ok.inj ran]; exact hb
  split at ran
  · rw [← Except.ok.inj ran]; exact hc
  split at ran
  · exact ((hc.trans (.cells _ _)).trans (.lowered _ _ _)).trans (.accesses ran)
  · exact hc.trans (.pruned ran)

theorem propagated (q : CheckedProc) (inputs : InputPlan) :
    (constants q inputs stable).decl = q.decl := (Preserves.propagated q inputs).decl

theorem borrowed (q : CheckedProc) (inputs : InputPlan) :
    (Borrows.lower q inputs reads stable).decl = q.decl := (Preserves.borrowed q inputs).decl

theorem lowered (q : CheckedProc) (inputs : InputPlan) (eff : EffectPlan) :
    (lowerAccesses q inputs eff).decl = q.decl := (Preserves.lowered q inputs eff).decl

theorem pruned (ran : prune q = .ok out) : out.decl = q.decl := (Preserves.pruned ran).decl

theorem accesses (ran : simplifyAccesses q inputs eff = .ok out) : out.decl = q.decl := (Preserves.accesses ran).decl

theorem declaration (ran : rewriteThrough q inputs eff opts stage = .ok out) : out.decl = q.decl := (Preserves.rewrite ran).decl

end ViveProofs.Diagnostics.Debug.Rewrite
