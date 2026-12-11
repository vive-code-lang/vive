-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Declaration
import ViveProofs.CoreSyntax.Composition.Template.Alignment
import ViveProofs.CoreSyntax.Composition.Template.Interval
import ViveProofs.Parser.Family.Pass.Origin

/-! Pair physical storage declarations in the actual full source.
    Only the original file is needed to verify each storage template.
    A successful declaration pass, with any set of imported families,
    consequently satisfies the paired syntax at each selecting event. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Grammar (Rules Rule Derives Vocabulary)
open Grammar (Closed)
open Vive.Source.Comments (templateRows templateMask)

def Matched (sg cg : Rules) (path : String) (src : Array String) (i : Nat) :=
  ∀ b, Vive.Surface.Frame.StaticBlock.read path src i = .ok b → Storage b →
    Members sg cg path src i b ∧ Copies sg cg path b

def matched (c : Closed sg) (cg path src i) : Decidable (Matched sg cg path src i) := by
  unfold Matched
  cases Vive.Surface.Frame.StaticBlock.read path src i with
  | error => exact .isTrue (by intros; contradiction)
  | ok b =>
    simp only [Except.ok.injEq,forall_eq']
    letI := members c cg path src i b
    infer_instance

def Trigger (src : Array String) (hidden : Std.HashSet Nat) (i : Nat) :=
  Vive.Surface.Frame.FamilyPass.classify (hidden.contains (i+1)) src[i]! = .selection

instance : Decidable (Trigger src hidden i) := by unfold Trigger; infer_instance

def Verified (sg cg : Rules) (path text : String) :=
  let input := templateRows text
  ∀ i ∈ List.range input.1.size, Trigger input.1 (templateMask input) i → Matched sg cg path input.1 i

def verified (c : Closed sg) (cg path text) : Decidable (Verified sg cg path text) :=
  letI : DecidablePred (Matched sg cg path (templateRows text).1) := matched c cg path _
  inferInstanceAs (Decidable (∀ i ∈ List.range (templateRows text).1.size, Trigger (templateRows text).1 (templateMask (templateRows text)) i →
    Matched sg cg path (templateRows text).1 i))

private theorem selected (h : Parser.Family.Pass.Step path src mask fs s e t) (pick : e.cause = .selection b) :
    Parser.Family.Pass.route mask src e.first = .selection := by cases h <;> cases pick; assumption

theorem Verified.event (ok : Verified sg cg path text) (doc : Parser.Family.Pass.Document path text deps p src es last)
    (member_ : e ∈ es) (pick : e.cause = .selection b) (storage : Storage b) :
    Members sg cg path src e.first b ∧ Aligned sg cg b e.rows := by
  obtain ⟨_,_,live,step⟩ := doc.event member_
  rw [←step.span.1] at live
  have m : Parser.Family.Collection.Mask (templateMask (templateRows text)) (Comments.Protected text) := fun _ => Comments.template_mask
  have t : Trigger src (templateMask (templateRows text)) e.first := (Parser.Family.Pass.route_eq m).trans (selected step pick)
  obtain ⟨read,_,_,_,emit_,_,closed⟩ := doc.copied member_ pick
  unfold Verified at ok
  dsimp only at ok
  rw [Comments.rows_iff.mpr doc.input] at ok
  obtain ⟨good,checked⟩ := ok e.first (List.mem_range.mpr live) t b ((Parser.Family.Block.read_iff live).mpr read) storage
  refine ⟨good,?_⟩
  rintro ⟨p,i⟩ mem
  have part := List.mk_mem_zipIdx_iff_getElem?.mp mem
  unfold PairedPart
  cases label : rule p with
  | none => trivial
  | some name =>
    intro j valid
    dsimp only
    rw [closed,picked_append emit_ part (List.mem_range.mp valid)]
    exact (checked.read emit_).part part label j valid

end ViveProofs.CoreSyntax.Composition.Template
