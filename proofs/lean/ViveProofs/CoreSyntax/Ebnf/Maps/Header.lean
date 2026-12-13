-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Maps.Shapes
import ViveProofs.CoreSyntax.Ebnf.Framed
import ViveProofs.CoreSyntax.Physical.Maps.Decision

/-! Recover a concrete map header under the paired Core grammar. -/
namespace ViveProofs.CoreSyntax.Ebnf.Maps
open Physical.Maps (Resolved Start Shape start reversal options)
open Grammar.Rule (ref)
open Vive.Core (MapCapture)

private theorem pair_ (r : Rules g) (resolved : Resolved h v s) : Written g pair [h.src,h.dst] := by
  obtain ⟨dst,src,output,input,_⟩ := resolved
  have y := Written.ofWords (r.bytes.layout_iff.mpr ⟨_,dst,rfl,output⟩)
  by_cases ip : h.src = "inplace"
  · rw [ip]
    exact ((Written.lit "inplace").seq y).right
  · rw [if_neg ip] at input
    exact ((Written.ofWords (r.bytes.layout_iff.mpr ⟨_,src,rfl,input⟩)).seq y).left

private theorem context (cap : Option MapCapture) : Written g capture (options cap) := by
  cases cap with
  | none => exact Written.absent
  | some c =>
    cases c with
    | word => exact ((Written.lit "with").seq (Written.lit "word").left).present
    | bytes => exact ((Written.lit "with").seq (Written.lit "bytes").right).present

private theorem direction (rev : Bool) : Written g reverse_ (reversal rev) := by
  cases rev
  · exact Written.absent
  · exact (Written.lit "reverse").present

private theorem body (r : Rules g) (spec : Shape hidden args) : Written g request (args ++ ["\n"]) := by
  obtain ⟨h,_,⟨rfl,_,name,qualified⟩,resolved⟩ := spec
  have mapper : Written g (.alt id_ (.token "MODULE")) [h.mapper] := by
    rcases Bool.or_eq_true_iff.mp qualified with linked | path
    · exact (Written.linked (Header.symbol_iff.mp linked)).left
    · have q : Written g (.token "MODULE") [h.mapper] := Written.one (.token path)
      exact q.right
  have last := mapper.seq ((context h.capture).seq ((Written.authority h.spawn?).seq Written.nl))
  have args := (pair_ r resolved).seq last
  simpa [Physical.Maps.words,Physical.Maps.tail,List.append_assoc] using
    (Written.linked name).seq ((direction h.reverseInput).seq args)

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
