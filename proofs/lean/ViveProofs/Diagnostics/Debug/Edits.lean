-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Rewrite
import ViveProofs.Diagnostics.SourceRows.Origin
import Vive.Core.Optimize.Sites

/-! The extent of every local optimizer rewrite and the source PC of each fault and successful return. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core

namespace Edits
open Optimizer

private abbrev State := MProd Bool (Array Instr)

private theorem installed (q : CheckedProc) (inputs : String → List Nat) (flag : Bool) (h : SourcePC q.code code) :
    SourcePC q.code (if flag then q.withCode code inputs else q).code := by
  cases flag
  · exact .refl _
  · exact h.trans (.allocated ..)

private theorem next {xs : List α} {edit : α → State → Id (ForInStep State)}
    (ready : SourcePC code initial.snd) (rule : ∀ x s, SourcePC s.snd (edit x s).run.value.snd) :
    SourcePC code (forIn xs initial edit).run.snd := ready.trans (.loop MProd.snd rule)

private theorem fields {xs : Array (Nat × Nat)} {edit : Nat × Nat → Array Instr → Id (ForInStep (Array Instr))}
    (rule : ∀ x s, SourcePC s (edit x s).run.value) :
    SourcePC code (forIn xs code edit).run := by
  rw [← Array.forIn_toList]
  exact SourcePC.loop id rule

theorem borrowed (q : CheckedProc) (inputs : InputPlan) (summary : String → CallSummary) :
    SourcePC q.code (Borrows.lower q inputs summary stable).code := by
  unfold Borrows.lower
  dsimp only [Id.run,bind,pure,Id.instMonad]
  split <;> apply installed
  all_goals try
    apply fields
    rintro ⟨pc,home⟩ rows
    dsimp only
    split <;> first | exact .refl _ | exact .step
  simp only [Std.Range.forIn'_eq_forIn'_range',Std.Range.forIn_eq_forIn_range']
  apply next
  · dsimp only
    refine SourcePC.trans ?_ (SourcePC.loop' MProd.snd ?_)
    · apply fields
      rintro ⟨pc,home⟩ rows
      dsimp only
      split <;> first | exact .refl _ | exact .step
    rintro pc h ⟨b,rows⟩
    dsimp only
    repeat' first | exact .refl _ | exact .step | split
  rintro pc ⟨b,rows⟩
  dsimp only
  repeat' first | exact .refl _ | exact .step | exact .jump | split

theorem propagated (q : CheckedProc) (inputs : InputPlan) : SourcePC q.code (constants q inputs stable).code := by
  unfold constants
  cases WordPropagation.analyze q inputs (stable? := stable) with
  | none => exact .refl _
  | some plan => exact plan.materialize_sites inputs

theorem lowered (q : CheckedProc) (inputs : InputPlan) (eff : EffectPlan) :
    SourcePC q.code (lowerAccesses q inputs eff).code := by
  unfold lowerAccesses
  dsimp only [Id.run,bind,pure,Id.instMonad]
  split <;> try exact .refl _
  split <;> try exact .refl _
  apply installed
  simp only [Std.Range.forIn'_eq_forIn'_range']
  apply SourcePC.loop' (init := (⟨false,q.code⟩ : State)) MProd.snd
  rintro pc h ⟨changed,rows⟩
  dsimp only
  repeat' first | exact .refl _ | exact .step | split

private theorem refused (ran : refuseDead? code flow = some out) : SourcePC code out := by
  unfold refuseDead? at ran
  dsimp only [Id.run,bind,pure,Id.instMonad] at ran
  split at ran <;> try contradiction
  simp only [Std.Range.forIn'_eq_forIn'_range'] at ran
  generalize scan : forIn' (m := Id) (_ : List Nat) _ _ = state at ran
  have kept := SourcePC.gathered MProd.snd scan (by
    rintro i h ⟨flag,body⟩
    dsimp only
    repeat' first | exact .refl _ | exact .refused | split)
  split at ran <;> try contradiction
  cases Option.some.inj ran
  exact kept

theorem prunedCode (ran : pruneCode code = .ok out) : SourcePC code out := by
  obtain ⟨flow,_,ran⟩ := Result.bind_ok ran
  cases Except.ok.inj ran
  cases h : refuseDead? code flow
  · exact .refl _
  · exact refused h

theorem pruned (ran : prune q = .ok out) : SourcePC q.code out.code := by
  unfold prune at ran
  split at ran
  · cases ran; exact .refl _
  simp only [pure_bind] at ran
  obtain ⟨flow,_,ran⟩ := Result.bind_ok ran
  cases Except.ok.inj ran
  cases h : refuseDead? q.code flow
  · exact .refl _
  · exact (refused h).trans (.allocated ..)

theorem accesses (ran : simplifyAccesses q inputs eff = .ok out) : SourcePC q.code out.code := by
  unfold simplifyAccesses at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  dsimp only at ran
  split at ran <;> simp only [pure_bind,bind_pure,Std.Range.forIn'_eq_forIn'_range'] at ran
  · obtain ⟨⟨b,rows⟩,scan,done⟩ := Result.bind_ok ran
    have kept := SourceRows.loop' (fun s : State => SourcePC q.code s.snd) scan (.refl _) (by
      rintro i h ⟨b,rows⟩ prior
      dsimp only
      repeat' first
        | rw [Result.ensures_pure]; exact prior
        | rw [Result.ensures_pure]; exact prior.trans .step
        | split)
    split at done
    · obtain ⟨_,pruning,done⟩ := Result.bind_ok done
      cases Except.ok.inj done
      exact (kept.trans (prunedCode pruning)).trans (.allocated ..)
    · exact pruned done
  · exact pruned ran

private theorem cellInstall (code : Array Instr) (plans : List FixedScalars.Plan) :
    SourcePC code (FixedScalars.install code plans) := by
  unfold FixedScalars.install
  apply SourcePC.map
  intro i old h
  cases old <;> try rfl
  exfalso
  split at h <;> cases h

private theorem cellApplied (q : CheckedProc) (plans : List FixedScalars.Plan) (inputs : String → List Nat) (occupancy : Array Occupancy) :
    SourcePC q.code ({q.withCode (FixedScalars.install q.code plans) inputs with occupancy} : CheckedProc).code :=
  (cellInstall q.code plans).trans (SourcePC.allocated q _ inputs)

theorem cells (q : CheckedProc) (inputs : InputPlan) :
    SourcePC q.code (FixedScalars.lower q (inputs.getD · [])).code := by
  unfold FixedScalars.lower
  dsimp only [Id.run,bind,pure,Id.instMonad]
  split
  · exact .refl _
  split
  · exact .refl _
  · exact cellApplied ..

private theorem branchInstall (code : Array Instr) (bs : List PredicateBranches.Branch) :
    SourcePC code (PredicateBranches.install code bs) := by
  induction bs generalizing code with
  | nil => exact .refl _
  | cons b rest ih => exact SourcePC.step.trans (ih _)

theorem predicates (q : CheckedProc) inputs : SourcePC q.code (PredicateBranches.lower q inputs).code := by
  unfold PredicateBranches.lower
  dsimp only
  split
  · exact .refl _
  · exact (branchInstall _ _).trans (SourcePC.allocated ..)

theorem rewrite (ran : rewriteThrough q inputs eff opts stage = .ok out) : SourcePC q.code out.code := by
  let stable := eff.stableFields? q.decl.name
  let b := if opts.borrows then Borrows.lower q inputs (fun name => eff.summary name) stable else q
  have hb : SourcePC q.code b.code := by unfold b; split <;> first | exact borrowed .. | exact .refl _
  let c := if opts.constants then PredicateBranches.lower (constants b inputs stable) (inputs.getD · []) else b
  have hc : SourcePC q.code c.code := by
    unfold c
    split
    · exact (hb.trans (propagated ..)).trans (predicates ..)
    · exact hb
  change (if stage == .input then pure q else if stage == .borrows then pure b else
    if stage == .constants then pure c else
    if opts.accesses then simplifyAccesses (lowerAccesses (FixedScalars.lower c (inputs.getD · [])) inputs eff) inputs eff else prune c) = _ at ran
  split at ran
  · cases ran; exact .refl _
  split at ran
  · rw [←Except.ok.inj ran]; exact hb
  split at ran
  · rw [←Except.ok.inj ran]; exact hc
  split at ran
  · exact ((hc.trans (cells ..)).trans (lowered ..)).trans (accesses ran)
  · exact hc.trans (pruned ran)
end Edits

end ViveProofs.Diagnostics.Debug
