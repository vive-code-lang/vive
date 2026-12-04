-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Documents.Source
import ViveProofs.CoreSyntax.Ebnf.Documents.Grammar

/-! Proof-producing recognition of the entire ordinary C0 document
    on the nonempty physical rows of the original source text. -/
namespace ViveProofs.CoreSyntax.Ebnf.Documents
open Grammar (Rules)
open Grammar.Rule (ref)
open FrameRules (printed)

def Source (g : Rules) (text : String) :=
  ∃ ws, Lexed text ws ∧ Ordinary.Attached ws.flatten ∧ Contents g (terms ws)

theorem source_iff (link : Ruleset g) :
    (Ordinary.Attached (lines text).flatten ∧ Accepts g (ref "document") (terms (lines text))) ↔ Source g text := by
  rw [contents_iff link]
  simp [Source,←lines_iff]

theorem Source.written (link : Ruleset g) (source : Source g text) :
    Written g (ref "document") ((lines text).flatMap printed) :=
  Documents.written link ((contents_iff link).mp ((source_iff link).mpr source).2)

private def found (g : Rules) (text : String) :=
  let ws := lines text
  decide (Ordinary.Attached ws.flatten) && (Grammar.search g vocabulary (ref "document") (terms ws)).isSome

private theorem found_iff (link : Ruleset g) : found g text ↔ Source g text := by
  rw [←source_iff link]
  simp [found,Grammar.search_iff]

def certify (link : Ruleset g) (text : String) : Except String (PLift (Source g text)) :=
  if ok : found g text then .ok ⟨(found_iff link).mp ok⟩ else .error "expected an ordinary Core document"

theorem certify_iff (link : Ruleset g) : (certify link text).isOk ↔ Source g text := by
  refine Iff.trans ?_ (found_iff link)
  unfold certify
  split <;> simp_all [Except.isOk,Except.toBool]

end ViveProofs.CoreSyntax.Ebnf.Documents
