-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Block
import ViveProofs.Inference.Origins.Readers
import Vive.Surface.Elaboration.Statements

/-! Lexical requirements of statement operands and their introduced declarations. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

abbrev Visit := Array Stmt → Solve Bool

def Smaller (r : Origin) (st : Stmt) (visit : Visit) :=
  ∀ body, sizeOf body < sizeOf st → ∀ bs, Whole r bs body.toList → Achieves r bs (visibleAfter bs body.toList) (visit body)

@[lexical_origin_steps] theorem annotated_ok (t) : Checks r bs (annotated t) := by
  unfold annotated
  apply Relates.bind Relates.get
  intro q
  dsimp only
  apply Relates.bind Relates.get
  intro u
  split
  · exact Relates.pure _
  split <;> keeps_origins

@[lexical_origin_steps] theorem expected_ok (t) : Checks r bs (expected? t) := by
  unfold expected?
  keeps_origins

theorem outcome_ok (h : All r bs e) : Checks r bs (outcome e) := by
  unfold outcome
  keeps_origins
  exact reads h _

theorem incoming {a : Solve α} {f : α → Solve β}
    (h : Checks r bs a) (k : ∀ x, Achieves r bs stop (f x)) : Achieves r bs stop (a >>= f) := sequence h k

theorem outgoing {a : Solve α} {f : α → Solve β}
    (h : Achieves r bs stop a) (k : ∀ x, Checks r stop (f x)) : Achieves r bs stop (a >>= f) := sequence h k

theorem Covers.unpack {ns : Array Token} (h : Covers r bs (.unpack tok ns e)) : declaredNames r ns := by
  intro t mem valid
  exact h.decl (by simp [declarations,namedBindings,mem,valid])

theorem Covers.pattern {ns : Array Token} (h : Covers r bs (.patternBind tag ns e body)) : declaredNames r ns := by
  intro t mem valid
  exact h.decl (by simp [declarations,namedBindings,mem,valid])

scoped macro "source_step " src:ident : tactic => `(tactic|
  first
    | (solve | apply reads; apply Covers.input $src; simp [inputs])
    | (solve | apply lookup_at; apply All.name; apply Covers.input $src; simp [inputs])
    | (solve | apply outcome_ok; apply Covers.input $src; simp [inputs])
    | (solve | apply capture_ok; apply Covers.input $src; simp [inputs])
    | (solve | apply bind_at; apply Covers.decl $src; simp [declarations])
    | origin_step)

scoped macro "source_pass " src:ident : tactic => `(tactic| repeat' source_step $src)

end ViveProofs.Inference.Origins
