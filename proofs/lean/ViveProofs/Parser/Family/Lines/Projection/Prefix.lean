-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Rows
import ViveProofs.Parser.Family.Lines.Projection.Columns
import Vive.Surface.Frame.Family.Projection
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
open Vive.Surface.Frame (CodeGroup TypeNames)
open Vive.Surface.Frame.CodeProjection (Prefix)
open Vive.Core.Result (bind_ok forIn_inv)
open Vive.Surface.Frame renaming Codes → Library, Expansion → Image
open Vive.Surface.Frame.CodeColumns (declare schema? vocabulary)

structure Book (g : CodeGroup) : Prop where
  names : ∀ item ∈ g.members.toList, Single item.1
  cells : ∀ a, g.attributes = some a → ∃ d names, a = .source d names ∧ Raw d.get.body

def Books (codes : Library) := ∀ key g, codes.group? key = some g → Book g

def Available (src : DeclarationFamily.BookSource) :=
  ∀ codes, src.get = .ok codes → Books codes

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

theorem declared (old : Books env) (input : Raw d.body) (h : declare env d names = .ok (out,g)) : Books out := by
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
    exact ⟨_,_,rfl,input⟩

theorem Books.variant (old : Books env) (row : Line) (qualify : String → String) : Books (env.includeVariant row qualify) := by
  unfold Library.includeVariant
  dsimp only [Id.run]
  split <;> try exact old
  split <;> try exact old
  split <;> try exact old
  apply overlay old (group (by assumption))

private theorem Books.selected (old : Books env) (stem key : String) : Books (Vive.Surface.Frame.CodeProjection.localCode env stem key) := by
  unfold Vive.Surface.Frame.CodeProjection.localCode
  dsimp only [Id.run]
  split <;> try exact old
  split <;> try exact old
  rename_i g found
  exact overlay old (old (stem ++ key) g (by simp [Library.group?,found])) _

theorem located (img : Image) (input : Raw rows) : Raw (rows.map img.locate) := by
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

private theorem physical {lines : Array String} (input : Written lines.toList) (i : Nat) : Single lines[i]! := by
  rw [getElem!_def]
  cases e : lines[i]? with
  | none => exact (by decide : Single "")
  | some s => exact input s (Array.mem_toList_iff.mpr (Array.mem_of_getElem? e))

/-- Short names can only reach an otherwise visible code group. -/
private theorem scoped_iff (codes : Library) (names : TypeNames) :
    Books (Vive.Surface.Frame.Logical.CodeScope.withTypes codes names) ↔ Books codes := by
  let aliases : TypeNames := {names with provider? := fun name => (codes.group? name).map CodeGroup.family <|> names.provider? name}
  unfold Vive.Surface.Frame.Logical.CodeScope.withTypes
  split
  · rfl
  constructor
  · intro expanded k g found
    apply expanded k g
    change (codes.direct[k]? <|> (codes.indirect.bind (· k) <|> (aliases.lookup? k).bind codes.group?)) = some g
    unfold Library.group? at found
    cases d : codes.direct[k]? <;> simp [d] at found ⊢
    · simp [found]
    · exact found
  · intro base k g found
    change (codes.direct[k]? <|> (codes.indirect.bind (· k) <|> (aliases.lookup? k).bind codes.group?)) = some g at found
    cases d : codes.direct[k]? with
    | some value => exact base k g (by simpa [Library.group?,d] using found)
    | none =>
      cases imp : codes.indirect.bind (· k) with
      | some value => exact base k g (by simpa [Library.group?,d,imp] using found)
      | none =>
        simp only [d,imp,Option.none_orElse] at found
        obtain ⟨name,_,read⟩ := Option.bind_eq_some.mp found
        exact base name g read

theorem advance {p : Prefix} (input : OutputRows previous.toList) (old : Books p.codes)
    (h : p.advance path previous = .ok out) : Books out.codes := by
  rw [Prefix.codes,scoped_iff] at old ⊢
  unfold Prefix.advance at h
  dsimp only at h
  generalize e : (previous.extract p.stop previous.size).map ExpandedRow.text = lines at h
  generalize Image.pack (previous.extract p.stop previous.size) = expanded at h
  have safe : Written lines.toList := e ▸ slice input _
  obtain ⟨codes,loop,eq⟩ := bind_ok h
  cases eq
  rw [Std.Range.forIn_eq_forIn_range'] at loop
  apply forIn_inv loop (fun s => Books s.groups) old
  intro i _ next s inv step
  split at step
  · cases step; exact inv
  simp only [pure_bind] at step
  split at step
  · cases step; exact inv
  split at step
  · split at step <;> cases step <;> exact inv
  split at step
  · obtain ⟨_,_,step⟩ := bind_ok step
    cases step; exact inv
  split at step
  · obtain ⟨_,_,step⟩ := bind_ok step
    cases step; exact inv
  split at step
  · obtain ⟨_,_,step⟩ := bind_ok step
    cases step; exact inv
  split at step
  · obtain ⟨_,_,step⟩ := bind_ok step
    cases step; exact (inv.variant _ _).selected _ _
  split at step <;> try {cases step; exact inv}
  have valid := capture (path:=path) (pos:=i) (types:=Thunk.pure next.types) safe (words (physical safe i))
  generalize Vive.Surface.Frame.CodeLookup.capture path lines i (Vive.Source.tokens lines[i]!) (Thunk.pure next.types) = d at step valid
  obtain ⟨_,qual,step⟩ := bind_ok step
  obtain ⟨⟨_,_⟩,dec,step⟩ := bind_ok step
  cases step
  exact (declared inv (qualify_rows (located expanded valid) qual) dec).selected _ _

end Projection

end Lines

end ViveProofs.Parser.Family
