-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Decision
import ViveProofs.CoreSyntax.Ebnf.Words

/-! A symbolic storage name is an original Surface family-name
    with every interpolation bound by the selecting header. Generic
    targets can also carry a parameter list. In
    table value positions a complete parameter can supply the
    literal in each copy. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Grammar (Rules Rule Derives Vocabulary)
open Vive.Surface (Token lex)

def Bound (names : Array String) (a b : Vive.Surface.Token) :=
  a.text = "{" → b.text ∈ names ∨ ("{" ++ b.text ++ "}") ∈ names

instance : Decidable (Bound names a b) := by unfold Bound; infer_instance

def Name (sg : Rules) (names : Array String) (text : String) (generic := false) :=
  ∃ ts, lex "<name>" text 1 = .ok ts ∧ (∀ p ∈ ts.toList.zip ts.toList.tail, Bound names p.1 p.2) ∧
    Derives sg Grammar.Lexical.vocabulary (.ref (if generic then "place-name" else "family-name")) ts.toList.dropLast

instance : Decidable (Name sg names text generic) := found _ _ (fun _ => inferInstance)

def Slot (sg : Rules) (names : Array String) (kind text : String) :=
  (kind ∈ ["NAME","SYMBOL","GENERIC-NAME","MODULE"] ∧ text.contains '{' ∧
      Name sg names text (kind == "GENERIC-NAME")) ∨
    (kind ∈ ["WORD-LITERAL","TABLE-WORD","QUOTED-BYTES","BE-QUOTED-BYTES"] ∧ text ∈ names)

instance : Decidable (Slot sg names kind text) := by unfold Slot; infer_instance

private def choices : Rule → List String
  | .literal w => [w]
  | .alt a b => choices a ++ choices b
  | _ => []

private theorem choice (hit : w ∈ choices r) : Ebnf.Accepts cg r [w] := by
  induction r with
  | literal => exact Ebnf.literal_iff.mpr (by rw [List.mem_singleton.mp hit])
  | alt l r a b =>
    rcases List.mem_append.mp hit with x|x
    · exact .left (a x)
    · exact .right (b x)
  | _ => cases hit

private def widths (cg : Rules) :=
  ["table-width","byte-layout"].flatMap fun name => ((cg.lookup name).map choices).getD []

private theorem width (hit : w ∈ widths cg) :
    ∃ name ∈ ["table-width","byte-layout"], Ebnf.Accepts cg (.ref name) [w] := by
  obtain ⟨name,n,m⟩ := List.mem_flatMap.mp hit
  refine ⟨name,n,?_⟩
  cases h : cg.lookup name with
  | none => simp [h] at m
  | some r => exact .ref h (choice (by simpa [h] using m))

def Parameter (sg : Rules) (names : Array String) (text : String) :=
  text ∈ names ∨ text.contains '{' ∧ Name sg names text

instance : Decidable (Parameter sg names text) := by unfold Parameter; infer_instance

def symbolic (sg cg : Rules) (names : Array String) : Vocabulary String :=
  let sizes := widths cg
  { literal := fun k w => k == w || (sizes.contains k && decide (Parameter sg names w))
    token := fun k w => Ebnf.vocabulary.token k w || decide (Slot sg names k w) }

theorem literal (hit : (symbolic sg cg names).literal value word) :
    value = word ∨ Parameter sg names word ∧ ∃ name ∈ ["table-width","byte-layout"], Ebnf.Accepts cg (.ref name) [value] := by
  simp only [symbolic,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at hit
  rcases hit with x|⟨v,p⟩
  · exact .inl x
  · exact .inr ⟨p,width v⟩

theorem symbolic_iff : (symbolic sg cg names).token kind text ↔ Ebnf.vocabulary.token kind text ∨ Slot sg names kind text := by
  simp [symbolic]

end ViveProofs.CoreSyntax.Composition.Template
