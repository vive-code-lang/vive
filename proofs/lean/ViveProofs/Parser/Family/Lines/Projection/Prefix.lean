-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.Columns
import ViveProofs.Parser.Family.Projection.Expansion
import Vive.Core.Result.Lists

/-! Projected books accumulate declarations from the previous
    physical output. Their vocabulary has validated names and
    their retained attributes come from the original source rows. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Source (Line)
namespace Projection
open Vive.Source (Declaration)
open Vive.Surface.Frame (CodeGroup)
open Vive.Surface.Frame.CodeProjection (Prefix)
open Vive.Core.Result (bind_ok forIn_inv)
open Vive.Surface.Frame renaming Codes → Library, Expansion → Image
open Vive.Surface.Frame.CodeColumns (declare schema? vocabulary)

structure Book (g : CodeGroup) : Prop where
  names : ∀ item ∈ g.members.toList, Single item.1
  cells : ∀ a, g.attributes = some a → ∃ d, a = .source d ∧ Raw d.get.body

def Books (codes : Library) := ∀ key g, codes.group? key = some g → Book g

theorem init : Books {} := by intro k g hit; simp [Library.group?] at hit

private theorem group (h : CodeGroup.read title_ data = .ok g) : Book g := by
  have legal := (Codes.read_sound h).index.legal
  refine ⟨fun _ m => name (legal.bounds _ m).1,?_⟩
  unfold CodeGroup.read at h
  obtain ⟨_,_,h⟩ := bind_ok h
  split at h <;> try contradiction
  cases h
  simp

private theorem overlay {env : Library} (old : Books env) (valid : Book g) (k : String) :
    Books {env with direct:=env.direct.insert k g} := by
  intro n b hit
  unfold Library.group? at hit
  simp only [Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases hit; exact valid
  · exact old _ _ hit

theorem declared (old : Books env) (input : Raw d.body) (h : declare env d = .ok (out,g)) : Books out := by
  unfold declare Library.declare at h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨pre,read,h⟩ := bind_ok h
  have good := group read
  cases attr : schema? d <;> simp only [attr,Option.map,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  · rw [←h.1]; exact overlay old good _
  · rw [←h.1]
    apply overlay old
    refine ⟨good.names,?_⟩
    intro a eq
    cases eq
    exact ⟨_,rfl,input⟩

theorem Books.variant (old : Books env) (row : Line) : Books (env.includeVariant row) := by
  unfold Library.includeVariant
  dsimp only [Id.run]
  split <;> try exact old
  split <;> try exact old
  split <;> try exact old
  apply overlay old (group (by assumption))

private theorem located (img : Image) (input : Raw rows) : Raw (rows.map img.locate) := by
  intro x mem
  rw [Array.toList_map] at mem
  obtain ⟨r,at_,rfl⟩ := List.mem_map.mp mem
  unfold Image.locate
  split <;> exact input r at_

private theorem slice {rows : Array ExpandedRow} (h : OutputRows rows.toList) (start : Nat) :
    Written ((rows.extract start rows.size).map ExpandedRow.text).toList := by
  rw [Array.toList_map,Array.toList_extract]
  apply OutputRows.written
  exact fun _ m => h _ (List.mem_of_mem_drop (List.mem_of_mem_take m))

private theorem capturedRows (words : List String) : (Vive.Surface.Frame.CodeLookup.capture path lines i words types).body =
    (Lookup.block path lines i types).body := by
  have h := congrArg Vive.Source.Declaration.body (Lookup.capture_eq (path:=path) (lines:=lines) (pos:=i) (types:=types))
  exact h

theorem advance {p : Prefix} (input : OutputRows previous.toList) (old : Books p.codes)
    (h : p.advance path previous = .ok out) : Books out.codes := by
  unfold Prefix.advance at h
  dsimp only at h
  generalize e : (previous.extract p.stop previous.size).map ExpandedRow.text = lines at h
  generalize Image.pack (previous.extract p.stop previous.size) = expanded at h
  have safe : Written lines.toList := e ▸ slice input _
  obtain ⟨codes,loop,eq⟩ := bind_ok h
  cases eq
  rw [Std.Range.forIn_eq_forIn_range'] at loop
  apply forIn_inv loop (fun s => Books s.codes) old
  intro i _ next s inv step
  split at step
  · cases step; exact inv
  simp only [pure_bind] at step
  split at step
  · cases step; exact inv
  split at step
  · obtain ⟨_,_,step⟩ := bind_ok step
    cases step; exact inv
  split at step
  · cases step; exact inv.variant _
  split at step <;> try {cases step; exact inv}
  simp only [pure_bind,capturedRows] at step
  obtain ⟨_,qual,step⟩ := bind_ok step
  obtain ⟨⟨_,_⟩,dec,step⟩ := bind_ok step
  cases step
  exact declared inv (qualify_rows (located _ (capture safe)) qual) dec

end Projection

end Lines

end ViveProofs.Parser.Family
