-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Inference.Closure
import ViveProofs.CoreSyntax.Layouts.Inference.Signature
import ViveProofs.CoreSyntax.Layouts.Declaration

/-! Every changed parameter is a previously bare slot whose new
    type has a derivation in the module set's physical type graph.
    Declared types, role flags and both exits are retained. -/
namespace ViveProofs.CoreSyntax.Layouts.Inference
open Vive.Frontend.Layouts (Graph Facts Site annotateField constraints collectFacts annotate annotated infer)
open Vive.Source (Field Formal Procedure Declaration Module)

def Filled (g : Graph) (seed : Facts) (site : Site) (old new : Field) :=
  new = old ∨ ∃ f ty, old = .slot f ∧ f.type = none ∧ Derives g seed ((site,f.name),ty) ∧
    new = .slot {f with type := some ty}

theorem annotated_field (g : Graph) (seed : Facts) (site : Site) (field : Field) :
    Filled g seed site field (annotateField (g.close seed) site field) := by
  cases field
  case slot f =>
    cases old : f.type
    · cases t : (g.close seed)[(site,f.name)]?
      · left; simp [annotateField,Option.orElse,old,t]; rw [←old]
      · right
        exact ⟨f,_,rfl,old,(close_spec ..).sound _ t,by simp [annotateField,Option.orElse,old,t]⟩
    · left; simp [annotateField,Option.orElse,old]; rw [←old]
  all_goals exact .inl rfl

theorem fill_iff (ok : Coherent g seed) (bare : (f : Formal).type = none) :
    annotateField (g.close seed) site (.slot f) = .slot {f with type := some ty} ↔
      Derives g seed ((site,f.name),ty) := by
  rw [←close_iff ok]
  unfold annotateField
  simp only [bare,Option.orElse]
  constructor
  · intro e
    exact congrArg Formal.type (Field.slot.inj e)
  · intro eq; rw [eq]

def Signature (g : Graph) (seed : Facts) (path : String) (old new : Procedure) :=
  new = {old with frame := {old.frame with entry := new.frame.entry}} ∧
    Matches (Filled g seed (path,(old.name.splitOn "<").head!)) old.frame.entry new.frame.entry

def Publication (g : Graph) (seed : Facts) (path : String) (old new : Declaration) :=
  ∀ p, old.procedure = some p → ∃ q, new.procedure = some q ∧ Signature g seed path p q

def Published (g : Graph) (seed : Facts) (old new : Module) :=
  Matches (Publication g seed (old.file.getD "")) old.declarations.toList new.declarations.toList

private theorem retained (g : Graph) (seed : Facts) (m : Module) : Published g seed m m := by
  apply Matches.refl
  exact fun _ p read => ⟨p,read,rfl,.refl (fun _ => .inl rfl) _⟩

private theorem assigned (g : Graph) (seed : Facts) (path : String) (d : Declaration) :
    Publication g seed path d (annotate (g.close seed) path d) := by
  intro p read
  simp only [annotate,read,Index.siteOf_eq,Index.stem,←Text.splitOn_head]
  exact ⟨_,rfl,rfl,.map (annotated_field _ _ _) _⟩

theorem publishes (ms : List Module) :
    let c := constraints ms
    Matches (Published c.graph c.initial) ms (infer ms) := by
  unfold infer Vive.Frontend.Layouts.annotations
  split
  · apply Matches.map
    intro m
    simp only [Published,annotated,Array.toList_map,collectFacts]
    exact Matches.map (assigned _ _ _) _
  · exact Matches.refl (retained _ _) _

end ViveProofs.CoreSyntax.Layouts.Inference
