-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Member
import ViveProofs.Parser.Family.Fragment.Window
import ViveProofs.CoreSyntax.Composition.Template.Pairing

/-! In a paired derivation the production selector supplies the
    exact interval of emitted rows. One syntax tree covers the
    symbolic and concrete Core vocabulary at each word. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Grammar (Rules Rule Derives Vocabulary)
open Vive.Surface.Frame (StaticBlock ExpandedRow)
open Parser.Family.Output (Selection)

def Rendered (sg cg : Rules) (b : StaticBlock) (output : List ExpandedRow) (pos : Nat) (p : Part) (name : String) :=
  let xs := stream p.source
  ∀ i ∈ List.range b.family.rows.size,
    let rs := picked b output i pos p.source.length
    (Parser.Family.Fragment.Begins rs ∧ Parser.Family.Fragment.Quiet rs) ∧ Paired cg (symbolic sg cg b.family.names) (.ref name) xs (stream (rs.map ExpandedRow.text))

instance : Decidable (Rendered sg cg b out pos p name) := by unfold Rendered; infer_instance

theorem Rendered.copy (r : Rendered sg cg b out pos p name) (live : i < b.family.rows.size) :
    Ebnf.Accepts cg (.ref name) (stream ((picked b out i pos p.source.length).map ExpandedRow.text)) :=
  (r i (List.mem_range.mpr live)).2.sides.2

def PairedPart (sg cg : Rules) (b : StaticBlock) (out : List ExpandedRow) (q : Part × Nat) :=
  match rule q.1 with
  | some name => Rendered sg cg b out (offset (parts b) q.2) q.1 name
  | none => True

instance : Decidable (PairedPart sg cg b out p) := by unfold PairedPart; split <;> infer_instance

def Aligned (sg cg : Rules) (b : StaticBlock) (out : List ExpandedRow) :=
  ∀ p ∈ (parts b).zipIdx, PairedPart sg cg b out p

instance : Decidable (Aligned sg cg b out) := by unfold Aligned; infer_instance

theorem Aligned.part (h : Aligned sg cg b out) (here : (parts b)[i]? = some p) (physical : rule p = some name) :
    Rendered sg cg b out (offset (parts b) i) p name := by
  have hit : (parts b).zipIdx[i]? = some (p,i) := by simp [here]
  simpa [PairedPart,physical] using h (p,i) (List.mem_of_getElem? hit)

def Copies (sg cg : Rules) (path : String) (b : StaticBlock) :=
  ∃ out, Selection path b out ∧ Aligned sg cg b out

instance : Decidable (Copies sg cg path b) := by
  unfold Copies
  simp only [←emit_iff]
  exact found _ _ (fun _ => inferInstance)

theorem Copies.read (h : Copies sg cg path b) (selected : Selection path b out) :
    Aligned sg cg b out := by
  obtain ⟨_,s,h⟩ := h
  rwa [Except.ok.inj ((emit_iff.mpr s).symm.trans (emit_iff.mpr selected))] at h

end ViveProofs.CoreSyntax.Composition.Template
