-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Dispatch.Binding
import ViveProofs.CoreSyntax.Ebnf.Invocation.Derivation

/-! Project the actual reader and grant checker into the ordinary
    maintained grammar. The lexical inputs here are the tag, target,
    places and label names from the authored row. -/
namespace ViveProofs.CoreSyntax.Ebnf.Invocation
open Header (Name)
open Vive.Source.Dispatch (Transfer)

def Slots (args : List String) := Call.places args = ["-"] ∨ args ≠ [] ∧ ∀ w ∈ Call.places args, CutRule.Place w

def Ends : Transfer → Prop
  | .call args y n miss => Slots args ∧ Name y ∧ Name n ∧ Fallback miss
  | .tail miss => Name miss

def Lexical (d : Vive.Source.Dispatch) := Name d.tag ∧ Targets d.targets ∧ Ends d.transfer

theorem form_of_dispatch (read : Dispatch.Reads words d) (grant : Dispatch.Granted p d cut)
    (lex : Lexical d) : Form words := by
  cases read with
  | call a b =>
    obtain ⟨tag,arms,slots,ok,no,miss⟩ := lex
    rw [a.1,b.1]
    refine .dispatch tag arms ?_ ok no miss
    simp only [Dispatch.Granted,Dispatch.explicit] at grant
    rcases slots with dash | ⟨ne,named⟩
    · exact .inl (CutRule.granted_empty dash (fun _ m => grant.atom m))
    exact CutRule.compatible grant ne named
  | tail a =>
    rw [a.1]
    exact .taildispatch lex.1 lex.2.1 lex.2.2

theorem indexed (r : Ruleset g) (read : Dispatch.Reads site.words d) (lex : Lexical d)
    (done : Vive.Core.Check.Dispatch.expand scope p pc site = .ok blocks) :
    Written g (.ref "instruction") site.words := by
  obtain ⟨_,ready,_⟩ := (Dispatch.expand_iff read).mp done
  exact (form_of_dispatch read ready.1 lex).written r

end ViveProofs.CoreSyntax.Ebnf.Invocation
