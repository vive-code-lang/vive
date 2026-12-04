-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Expression
import ViveProofs.Inference.Origins.Solver
import Vive.Surface.Elaboration.Expressions

/-! A resolved host path retains its original root and its syntactically enclosed index operands. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Host

structure Inside (r : Origin) (bs : Scope) (path : Path) : Prop where
  root : refers r bs path.root
  index : ∀ s e ty, Step.index s e ty ∈ path.steps → All r bs e

private theorem pushed (old : Inside r bs p) (one : ∀ s i t, Step.index s i t = step → All r bs i) :
    Inside r bs {p with steps := p.steps.push step,type := ty} := by
  refine ⟨old.root,?_⟩
  intro s i t mem
  rcases Array.mem_push.mp mem with existing | newest
  · exact old.index _ _ _ existing
  · exact one _ _ _ newest

theorem path (e : Expr) (ok : All r bs e) (found : resolveWith.walk field locals e = .ok (some p)) :
    Inside r bs p := by
  cases e <;> simp only [resolveWith.walk, pure, Except.pure] at found <;> try {cases found}
  case name n =>
    split at found <;> try {cases found}
    split at found <;> cases found <;> exact ⟨ok.name,by simp⟩
  case field base name =>
    obtain ⟨prev, hit, found⟩ := Vive.Core.Result.bind_ok found
    cases prev with
    | none => cases found
    | some q =>
      have keep := path base (ok.operand (by simp [operands])) hit
      dsimp only at found
      split at found
      · split at found <;> try contradiction
        cases found
        exact pushed keep (by simp)
      · obtain ⟨_, _, found⟩ := Vive.Core.Result.bind_ok found
        cases found
        exact pushed keep (by simp)
      · contradiction
  case index base site i =>
    obtain ⟨prev, hit, found⟩ := Vive.Core.Result.bind_ok found
    cases prev with
    | none => cases found
    | some q =>
      have keep := path base (ok.operand (by simp [operands])) hit
      dsimp only at found
      split at found <;> try contradiction
      cases found
      apply pushed keep
      rintro _ _ _ eq
      cases eq
      exact ok.operand (by simp [operands])

@[lexical_origin_steps] theorem hostPath_ok (e) : Checks r bs (hostPath e) := by
  unfold hostPath
  keeps_origins

private theorem resolved (all : All r bs e) (hit : Host.resolve schema vars e = .ok (some p)) : Inside r bs p :=
  path e all hit

theorem host (all : All r bs e) (run : Reads (hostPath e) q (some located) z) : Inside r bs located.val := by
  unfold hostPath at run
  obtain ⟨_,_,init,run⟩ := (reads_bind ..).mp run
  cases init
  repeat' first
    | (solve | cases run)
    | split at run
    | (obtain ⟨_,_,_,run⟩ := (reads_bind ..).mp run; try dsimp only at run)
  all_goals
    have same := congrArg Subtype.val (Option.some.inj ((ViveProofs.Parser.reads_pure _).mp run).1)
    rw [←same]
    apply resolved all
    assumption

theorem inspect {f : Option {p // SmallerIndices e p} → Solve α} (all : All r bs e)
    (yes : ∀ p, Inside r bs p.val → Checks r bs (f (some p))) (no : Checks r bs (f none)) :
    Checks r bs (hostPath e >>= f) := by
  constructor
  intro q x z run good
  obtain ⟨result,w,read,run⟩ := (reads_bind ..).mp run
  have stay := (hostPath_ok e).success read good
  cases result with
  | none => exact no.success run stay
  | some p => exact (yes p (host all read)).success run stay

end ViveProofs.Inference.Origins
