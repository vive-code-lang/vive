-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Header
import ViveProofs.CoreSyntax.Composition.Template.Member

/-! The production family selector bounds the header and body
    of the original interval. Each nested declaration has a
    syntactic witness. The interval ends with optional trivia. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Grammar (Rules Rule Derives Vocabulary)
open Grammar (Closed)
open Vive.Surface.Frame (StaticBlock ExpandedRow)
open Parser.Family.Output (Selection)

def Members (sg cg : Rules) (path : String) (source : Array String) (start : Nat) (b : StaticBlock) :=
  Prefix sg path source start b.body.first ∧ Payload sg cg path b

def members (c : Closed sg) (cg path source start b) : Decidable (Members sg cg path source start b) :=
  letI := payload c cg path b
  inferInstanceAs (Decidable (_ ∧ _))

def Trailing (source : Array String) (stop : Nat) :=
  ∀ s ∈ source.toList.drop stop, Vive.Surface.Frame.FamilyBody.content s = false

instance : Decidable (Trailing src stop) := by unfold Trailing; infer_instance

def Static (sg cg : Rules) (path hd : String) (xs : List String) :=
  let src := (hd::xs).toArray
  ∃ b, Parser.Family.Block path src 0 b ∧ Trailing src b.body.stop ∧ Members sg cg path src 0 b

def static_ (c : Closed sg) (cg path hd xs) : Decidable (Static sg cg path hd xs) := by
  let src := (hd::xs).toArray
  have live : 0 < src.size := by simp [src]
  change Decidable (∃ b, Parser.Family.Block path src 0 b ∧ Trailing src b.body.stop ∧ Members sg cg path src 0 b)
  simp only [←Parser.Family.Block.read_iff live]
  exact found _ _ (fun b => letI := members c cg path src 0 b; inferInstance)

end ViveProofs.CoreSyntax.Composition.Template
