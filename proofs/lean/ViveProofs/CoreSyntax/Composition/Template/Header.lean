-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Decision
import ViveProofs.Parser.Family.Grammar.Layout

/-! The header covers exactly the bounded slice read by the
    production static block parser. A multiline header derives
    the Surface rule on the uniquely placed logical tokens. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Grammar (Rules Rule Derives Vocabulary)
open Vive.Surface (Token)
open Parser.Family (Scanned Header Whole Block)
open Parser.Family.Form (StaticSchema gap)
open Grammar.Layout (Valid Spaced)
open Grammar.Rule (ref)

def Delimited (sg : Rules) (xs : List Vive.Surface.Token) :=
  ∃ ys, Valid xs ys ∧ Derives sg Grammar.Layout.vocabulary (.seq (ref "static-header") gap) ys

instance : Decidable (Delimited sg xs) := by
  unfold Delimited
  simp only [←Grammar.Layout.read_iff]
  exact found _ _ (fun _ => inferInstance)

def Written (sg : Rules) (first : Nat) (xs : List Vive.Surface.Token) :=
  if first = 1 then Derives sg Grammar.Lexical.vocabulary (ref "static-header") xs else Delimited sg xs

instance : Decidable (Written sg first xs) := by unfold Written; infer_instance

def Prefix (sg : Rules) (path : String) (source : Array String) (start first : Nat) :=
  ∃ ts, Scanned path (Block.source source start first) (start+1) ts ∧ Written sg (first-start) ts.toList.dropLast

instance : Decidable (Prefix sg path source start first) := by
  unfold Prefix
  simp only [←Parser.Family.scanned_iff]
  exact found _ _ (fun _ => inferInstance)

theorem Prefix.ofRead {rows : Array String} (h : StaticSchema sg) (live : start < rows.size) (read : Block path rows start b)
    (width : ∀ ts, Parser.Family.Block.Capture path rows start ts b.body.first →
      if b.body.first-start = 1 then '\n' ∉ (Block.source rows start b.body.first).toList else Spaced ts.toList.dropLast) :
    Prefix sg path rows start b.body.first := by
  obtain ⟨ts,cap,head,_⟩ := read
  have scan := cap.scan live
  refine ⟨ts,scan,?_⟩
  have w := width ts cap
  unfold Written
  by_cases single : b.body.first-start = 1
  · rw [if_pos single] at w ⊢
    exact Parser.Family.Form.static_line h w scan head
  · rw [if_neg single] at w ⊢
    exact (Parser.Family.Form.static_placed h scan head w).complete

end ViveProofs.CoreSyntax.Composition.Template
