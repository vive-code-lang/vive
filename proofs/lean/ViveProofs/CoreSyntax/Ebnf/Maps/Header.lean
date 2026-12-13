-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Maps.Operand
import ViveProofs.CoreSyntax.Ebnf.Framed
import ViveProofs.CoreSyntax.Physical.Maps.Decision

/-! A successful layout expansion supplies a lexical derivation
    of the unexpanded map header, with the original word groups. -/
namespace ViveProofs.CoreSyntax.Ebnf.Maps
open Physical.Maps (ValidTemplate Operand HeaderForm Start Shape start reversal options)
open Grammar.Rule (ref)
open Vive.Core (MapCapture)

private theorem template (h : ValidTemplate n) : Written g tpl [n] :=
  Written.one (.token (decide_eq_true h))

private theorem pair_ (r : Rules g) (a : Operand x) (b : Operand y) : Written g pair [x,y] := by
  exact ((Written.whole (r.operand_iff.mpr a)).seq (Written.whole (r.operand_iff.mpr b))).left

private theorem context (cap : Option MapCapture) : Written g capture (options cap) := by
  cases cap with
  | none => exact Written.absent
  | some c =>
    cases c with
    | word => exact ((Written.lit "with").seq (Written.lit "word").left).present
    | bytes => exact ((Written.lit "with").seq (Written.lit "bytes").right).present

private theorem grant (a : Option Bool) : Written g MethodRules.authority (Header.authorityWords a) := by
  cases a with
  | none => exact Written.absent
  | some b =>
    cases b
    · exact (Written.lit "!{}").right.present
    · exact (Written.lit "!{spawn}").left.present

private theorem direction (rev : Bool) : Written g reverse_ (reversal rev) := by
  cases rev
  · exact Written.absent
  · exact (Written.lit "reverse").present

private theorem body (r : Rules g) (spec : Shape args) : Written g request (args ++ ["\n"]) := by
  obtain ⟨h,⟨rfl,_,name⟩,valid,src,dst⟩ := spec
  have last := (Written.name (g := g) name).seq ((context h.capture).seq ((grant h.spawn?).seq Written.nl))
  have args := (pair_ r src dst).seq last
  simpa [Physical.Maps.words,Physical.Maps.tail,List.append_assoc] using
    (template valid).seq ((direction h.reverseInput).seq args)

theorem Rules.map (r : Rules g) (spec : Start ws) : Written g (ref "storage-map") (ws ++ ["\n"]) := by
  obtain ⟨hidden,args,rfl,form⟩ := spec
  have words := (Written.lit "map").seq (body r form)
  have raw : Written g header (Vive.Source.sourceHeader (start hidden args) ++ ["\n"]) := by
    cases hidden
    · exact (Written.lit "pub").present.seq words
    · exact Written.absent.seq words
  exact raw.grant (fun _ _ h => .ref (r.forms "storage-map" header (by simp [shapes])) h)

def Request (g : Grammar.Rules) (ws : List String) :=
  Start ws ∧ Written g (ref "storage-map") (ws ++ ["\n"])

theorem Rules.request_iff (r : Rules g) : Start ws ↔ Request g ws := ⟨fun x => ⟨x,r.map x⟩,And.left⟩

def requestDecision (r : Rules g) (ws : List String) : Decidable (Request g ws) :=
  decidable_of_iff (Start ws) r.request_iff

end ViveProofs.CoreSyntax.Ebnf.Maps
