-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.Language
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Alignment

/-! The paired clause vocabulary keeps the ordinary Core classes
    and adds two block classes interpreted by the S0 derivation
    checker at the source row's line number. -/
namespace ViveProofs.CoreSyntax.Composition.SurfaceRegion
open Grammar (Rules Closed Vocabulary Derives)
open Ebnf (Grouped clauses)

def lexical (mode : Bool) := if mode then "S0-FRAME-BLOCK" else "S0-BLOCK"

def vocabulary (sg : Rules) (path : String) (line : Nat) : Vocabulary (List String) where
  literal := clauses.literal
  token k ws := clauses.token k ws || match k, ws with
    | "S0-BLOCK", [code] => test sg path line false code
    | "S0-FRAME-BLOCK", [code] => test sg path line true code
    | _, _ => false

abbrev Joined (sg : Rules) (path : String) (line : Nat) (cg : Rules) := Derives cg (vocabulary sg path line)

theorem retained (h : Grouped cg t ws) : Joined sg path line cg t ws := by
  induction h with
  | token v => exact .token (by simp [vocabulary,v])
  | literal v => exact .literal v
  | seq _ _ a b => exact .seq a b
  | left _ a => exact .left a
  | right _ b => exact .right b
  | ref k _ a => exact .ref k a
  | absent => exact .absent
  | present _ a => exact .present a
  | nil => exact .nil
  | more _ _ a b => exact .more a b

theorem token_iff (closed : Closed sg) : (vocabulary sg path line).token (lexical mode) [code] ↔
    Language sg path line mode code := by
  cases mode <;> exact test_iff closed

theorem inner (closed : Closed sg) (ok : Language sg path line mode code) :
    Joined sg path line cg (.token (lexical mode)) [[code]] := .token ((token_iff closed).mpr ok)

theorem mark (w : String) : Joined sg path line cg (.literal w) [[w]] :=
  .literal (beq_self_eq_true _)

theorem newline : Joined sg path line cg (.token "NL") [["\n"]] := retained Ebnf.Grouped.newline

end ViveProofs.CoreSyntax.Composition.SurfaceRegion
