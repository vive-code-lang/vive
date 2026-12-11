-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Frame
import ViveProofs.Parser.Family.Directive.Head
import ViveProofs.CoreSyntax.Comments.Rows

/-! A concrete physical row witnesses the request for expansion.
    The outer prepass sees every LF-delimited row. Collection and
    expansion determine which candidates are inside comments. -/
namespace ViveProofs.Parser.Family.Directive
open Vive.Source (familyHead expandFrame)
open Vive.Source.Rows (Row)
open Vive.Surface.Frame (hasCodeLookup expandFamilies)
open CoreSyntax.File (Authored Document Stream)
open Text (Suffix window width)

def Trigger (text : String) (r : Row) :=
  let chars := r.slice.toString.toList
  (hasCodeLookup r.slice || Vive.Source.projectedCollection r.slice || Vive.Source.Bodies.selectsInstructions r.slice) ∨ ∃ rest, Suffix text r.slice.startPos.byteIdx (chars ++ rest) ∧ Recognized chars rest

theorem trigger_iff (h : Authored text r) : familyHead r.slice ↔ Trigger text r := by
  have eq := h.window
  unfold familyHead Trigger
  rw [Bool.or_eq_true]
  apply or_congr_right
  constructor
  · intro h_
    obtain ⟨rest,s⟩ := h.spelling
    exact ⟨rest,s,(any_iff s).mp (by rwa [eq])⟩
  · rintro ⟨rest,s,yes⟩
    rw [←eq]
    exact (any_iff s).mpr yes

def Requested (text : String) :=
  ∃ rows stop, Document text rows stop ∧ ∃ r ∈ rows, Trigger text r

theorem requested_iff : Vive.Source.Rows.any text familyHead ↔ Requested text := by
  constructor
  · intro yes
    obtain ⟨rows,stop,doc⟩ := Document.exists text
    obtain ⟨r,mem,hit⟩ := doc.any_iff.mp yes
    exact ⟨_,_,doc,r,mem,(trigger_iff (Stream.authored doc (Suffix.start text) r mem)).mp hit⟩
  · rintro ⟨rows,stop,doc,r,mem,hit⟩
    exact doc.any_iff.mpr ⟨r,mem,(trigger_iff (Stream.authored doc (Suffix.start text) r mem)).mpr hit⟩

def Wanted (text : String) (scope : Vive.Surface.Frame.TemplateScope) :=
  Requested text ∨ Vive.Source.directRequest text scope

theorem wanted_iff : (Vive.Source.Rows.any text familyHead || Vive.Source.directRequest text scope) ↔ Wanted text scope := by
  simp [Wanted,requested_iff]

theorem expand (h : Wanted text families) : expandFrame file text families codes = (do
    let expanded ← expandFamilies (file.getD "<source>") text families codes
    let localFamilyFile := file.filter fun path => !families.direct.fold (fun conflict _ family => conflict || family.file == path) false
    return expanded.map fun e => {e with localFamilyFile}) := by
  rw [expandFrame,if_pos (wanted_iff.mpr h)]

theorem direct (h : ¬Wanted text families) : expandFrame file text families codes = .ok none := by
  rw [expandFrame,if_neg (mt wanted_iff.mp h)]
  rfl

end ViveProofs.Parser.Family.Directive
