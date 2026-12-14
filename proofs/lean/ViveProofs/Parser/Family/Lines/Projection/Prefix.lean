-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Rows
import ViveProofs.Codes.Ordinals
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

def Books (codes : Library) :=
  (∀ key g, codes.group? key = some g → Book g) ∧
  (∀ id g, codes.provider? id = some g → Book g)

theorem Books.inDefinition (h : Books codes) (scope : Vive.Source.FileExports)
    (owner : Option Vive.Surface.Frame.ModuleSite := none) : Books (codes.inDefinition scope owner) := by
  refine ⟨?_,h.2⟩
  intro name g hit
  by_cases own : codes.sibling owner (·.codes) name
  · apply h.1 name g
    simpa [Library.group?,Library.inDefinition,own] using hit
  · cases sel : scope.codes[name]? <;> simp [Library.group?,Library.inDefinition,own,sel] at hit
    exact h.2 _ _ hit

theorem Books.atSite (h : Books codes) (s : Vive.Surface.Site) : Books (codes.atSite s) := by
  unfold Library.atSite
  cases codes.definition? s with
  | none => exact h
  | some scope => exact h.inDefinition scope _

def Available (src : DeclarationFamily.BookSource) :=
  ∀ codes, src.get = .ok codes → Books codes

theorem init : Books {} := by constructor <;> intro k g hit <;> simp [Library.group?] at hit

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
  refine ⟨?_,old.2⟩
  intro n b hit
  unfold Library.group? at hit
  simp only [Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases hit; exact valid
  · exact old.1 _ _ hit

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
  rename_i g found
  obtain ⟨_,plain,keys,_⟩ := Codes.caseOrdinals found
  exact overlay old ⟨fun _ m => name (keys _ m),by simp [plain]⟩ _

theorem located (img : Image) (input : Raw rows) : Raw (rows.map img.locate) := by
  intro x mem
  rw [Array.toList_map] at mem
  obtain ⟨r,at_,rfl⟩ := List.mem_map.mp mem
  unfold Image.locate Vive.Surface.Frame.locateLine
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

private theorem resolved (input : Raw d.body)
    (h : Vive.Surface.Frame.FamilyColumns.resolve d owner = .ok out) : Raw out.body := by
  unfold Vive.Surface.Frame.FamilyColumns.resolve at h
  obtain ⟨_,loop,eq⟩ := bind_ok h
  cases eq
  rw [←Array.forIn_toList,Array.toList_zipIdx] at loop
  apply forIn_inv loop Raw (by simp [Raw])
  rintro ⟨line,i⟩ mem _ _ inv step
  obtain ⟨_,values,eq⟩ := bind_ok step
  cases eq
  intro row hit
  simp only [Array.push_toList,List.mem_append,List.mem_singleton] at hit
  rcases hit with hit | rfl
  · exact inv _ hit
  intro value found
  obtain ⟨⟨raw,j⟩,at_,read⟩ := Vive.Core.Result.mapM_produced values found
  have original := input line (List.fst_mem_of_mem_zipIdx mem) raw (List.fst_mem_of_mem_zipIdx at_)
  simp only [pure_bind] at read
  split at read
  · cases read; exact original
  split at read
  · obtain ⟨n,_,eq⟩ := bind_ok read
    cases eq; exact number n
  · cases read; exact original

theorem bound_rows (input : Raw d.body)
    (h : Vive.Surface.Frame.FamilyColumns.bind scope d src offset = .ok out) : Raw out.body := by
  unfold Vive.Surface.Frame.FamilyColumns.bind at h
  obtain ⟨_,qual,h⟩ := bind_ok h
  obtain ⟨_,_,read⟩ := bind_ok h
  exact resolved (qualify_rows input qual) read

private theorem projected_rows (input : Raw d.body)
    (h : Vive.Surface.Frame.CodeProjection.bindCatalog scope src lines i d offset = .ok out) : Raw out.body := by
  unfold Vive.Surface.Frame.CodeProjection.bindCatalog at h
  simp only [pure_bind] at h
  split at h
  · exact bound_rows input h
  · cases h; exact input

private theorem Books.rendered {name : String} {cell : Thunk (Option CodeGroup × Option Vive.Surface.Frame.NamedRows)} (prior : Books codes)
    (read : ∀ g, cell.get.1 = some g → Book g) :
    Books {codes with rendered := codes.rendered.insert name cell} := by
  refine ⟨?_,prior.2⟩
  intro n g hit
  simp only [Library.group?, Std.TreeMap.getElem?_insert] at hit
  cases known : codes.direct[n]? <;> rw [known] at hit
  case some =>
    apply prior.1 n g
    simpa [Library.group?,known] using hit
  by_cases found : compare name n = .eq <;> simp only [found,↓reduceIte] at hit
  · exact read g hit
  · apply prior.1 n g
    simpa only [Library.group?,known] using hit

private theorem Books.retain (prior : Books codes) (new : Books updated) (name : String) :
    Books (Vive.Surface.Frame.CodeProjection.retain codes updated name) := by
  cases codes
  unfold Vive.Surface.Frame.CodeProjection.retain
  dsimp only
  split
  · exact new
  · apply Books.rendered prior
    exact new.1 name

/-- A projection keeps earlier issuers and applies the file reader's
    inventory to exactly the new rows. The vocabulary stays single-line. -/
theorem advanceIndex {p : Prefix} (input : OutputRows previous.toList) (old : Books p.codes)
    (h : p.advance path previous offset = .ok out) :
    let chunk := Image.pack (previous.extract p.stop previous.size)
    Books out.codes ∧ out.issued.get = Vive.Source.issuedDeclarations chunk
      (Vive.Source.LocalNames.inventory chunk.source) p.issued.get offset := by
  unfold Prefix.codes at old ⊢
  unfold Prefix.advance at h
  dsimp only at h
  split at h
  next empty =>
    cases h
    refine ⟨old,?_⟩
    have no : Vive.Source.LocalNames.inventory (Image.pack #[]).source = {} := by
      change Vive.Source.LocalNames.inventory "" = {}
      unfold Vive.Source.LocalNames.inventory Vive.Source.Rows.foldHeaders
      rw [Vive.Source.Rows.foldHeaders.walk]
      rfl
    rw [Array.isEmpty_iff.mp empty,no]
    rfl
  simp only [pure_bind] at h
  generalize e : (previous.extract p.stop previous.size).map ExpandedRow.text = lines at h
  generalize Image.pack (previous.extract p.stop previous.size) = expanded at h ⊢
  have safe : Written lines.toList := e ▸ slice input _
  obtain ⟨codes,loop,eq⟩ := bind_ok h
  cases eq
  rw [Std.Range.forIn_eq_forIn_range'] at loop
  let issuers := Vive.Source.issuedDeclarations expanded (Vive.Source.LocalNames.inventory expanded.source) p.issued.get offset
  apply forIn_inv loop (fun s => Books s.groups ∧ s.issued.get = issuers) ⟨old,rfl⟩
  intro i _ next s inv step
  split at step
  · cases step; exact inv
  split at step
  · obtain ⟨_,_,step⟩ := bind_ok step
    cases step
    refine ⟨?_,inv.2⟩
    apply Books.retain inv.1
    exact inv.1
  split at step
  · obtain ⟨d,_,step⟩ := bind_ok step
    cases step
    refine ⟨?_,inv.2⟩
    cases TypeNames.declared? d with
    | none => exact inv.1.variant _ _
    | some _ => exact inv.1.retain (inv.1.variant _ _) _
  split at step <;> try {cases step; exact inv}
  have valid := capture (path:=path) (pos:=i) safe (catalogWords (physical safe i))
  generalize Vive.Surface.Frame.CodeLookup.capture path lines i (Vive.Source.catalogWords lines[i]!.toSubstring) = d at step valid
  obtain ⟨_,bound,step⟩ := bind_ok step
  have valid := projected_rows valid (Vive.Core.Result.of_mapError bound)
  obtain ⟨_,qual,step⟩ := bind_ok step
  obtain ⟨⟨_,_⟩,dec,step⟩ := bind_ok step
  cases step
  exact ⟨inv.1.retain (declared inv.1 (qualify_rows (located expanded valid) qual) dec) _,inv.2⟩

theorem advance {p : Prefix} (input : OutputRows previous.toList) (old : Books p.codes)
    (h : p.advance path previous offset = .ok out) : Books out.codes := (advanceIndex input old h).1

theorem publish {p : Prefix} (input : OutputRows rows.toList) (old : Books p.codes) :
    Books (p.publish path rows inlineOnly).codes := by
  unfold Prefix.publish
  dsimp only [Id.run]
  split <;> try exact old
  split <;> try exact old
  split <;> try exact old
  rename_i name code matched
  apply Books.rendered old
  intro g hit
  change (match Prefix.advance {groups := p.groups, issued := p.issued, region := p.region} path rows p.stop with
      | .ok q => (q.groups.group? name, q.groups.namedRows? name)
      | .error issue => (none,some (Vive.Surface.Frame.NamedRows.invalid issue))).1 = some g at hit
  cases ready : Prefix.advance {groups := p.groups, issued := p.issued, region := p.region} path rows p.stop with
  | error e => rw [ready] at hit; cases hit
  | ok q => rw [ready] at hit; exact (advance (p:={groups := p.groups, issued := p.issued, region := p.region}) input old ready).1 name g hit

theorem emitted {p : Prefix} (input : OutputRows rows.toList) (old : Books p.codes) :
    Books (p.emitted path rows).codes := by
  unfold Prefix.emitted
  split <;> try exact old
  dsimp only
  split <;> try exact old
  split
  · apply publish _ old
    rw [Array.toList_extract]
    exact fun r hit => input r (List.mem_of_mem_drop (List.mem_of_mem_take hit))
  · exact old

end Projection

end Lines

end ViveProofs.Parser.Family
