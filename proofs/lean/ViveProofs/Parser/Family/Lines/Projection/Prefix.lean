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
open Vive.Surface.Frame.CodeColumns (declare schema?)

structure Book (g : CodeGroup) : Prop where
  names : ∀ item ∈ g.members.toList, Single item.1
  cells : ∀ a, g.attributes = some a → ∃ d names pending, a = .source d names pending ∧ Raw d.get.body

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

private theorem group (h : CodeGroup.read d columns = .ok g) : Book g := by
  have legal := (Codes.read_sound h).index.legal
  refine ⟨fun _ m => name (legal.bounds _ m).1,?_⟩
  simp [(Codes.read_identity h).2]

private theorem overlay {env : Library} (old : Books env) (valid : Book g) (k : String) :
    Books {env with direct:=env.direct.insert k g} := by
  refine ⟨?_,old.2⟩
  intro n b hit
  unfold Library.group? at hit
  simp only [Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases hit; exact valid
  · exact old.1 _ _ hit

theorem declared (old : Books env) (input : Raw d.body) (h : declare env d names pending = .ok (out,g)) : Books out := by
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
    exact ⟨_,_,_,rfl,input⟩

theorem Books.variant (old : Books env) (row : Line) (qualify : String → String) : Books (env.includeVariant row qualify) := by
  unfold Library.includeVariant
  dsimp only [Id.run]
  split <;> try exact old
  split <;> try exact old
  split <;> try exact old
  rename_i g found
  obtain ⟨_,plain,keys,_⟩ := Codes.caseOrdinals found
  apply overlay old
  exact ⟨fun _ m => name (keys _ m),by simp [plain]⟩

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
  intro row hit value found
  obtain ⟨i,k⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hit)
  obtain ⟨line,atLine,read⟩ := Vive.Core.Result.mapIdxM_source loop k
  have member := input line (Array.mem_toList_iff.mpr (Array.mem_of_getElem? atLine))
  split at read
  · cases read; exact member _ found
  simp only [pure_bind] at read
  obtain ⟨cells,values,eq⟩ := bind_ok read
  cases eq
  change value ∈ cells at found
  rw [Vive.Analysis.Indexed.mapIdxM_list] at values
  obtain ⟨⟨raw,j⟩,at_,read⟩ := Vive.Core.Result.mapM_produced values found
  have original := member raw (List.fst_mem_of_mem_zipIdx at_)
  simp only [pure_bind] at read
  split at read
  · cases read; exact original
  split at read
  · obtain ⟨n,_,checked⟩ := bind_ok read
    obtain ⟨_,_,eq⟩ := bind_ok checked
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
    Books out.codes ∧ out.codes.issued.get = Vive.Source.issuedDeclarations chunk
      (Vive.Source.LocalNames.inventory chunk.source) p.codes.issued.get offset := by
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
      dsimp only
      rw [Vive.Source.Rows.visit]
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
  refine ⟨?_,rfl⟩
  apply forIn_inv loop (fun s => Books s.2.groups) old
  intro i _ next s inv step
  split at step
  · cases step; exact inv
  split at step
  · obtain ⟨_,_,step⟩ := bind_ok step
    cases step
    apply Books.retain inv
    exact inv
  split at step
  · obtain ⟨d,_,step⟩ := bind_ok step
    cases step
    cases TypeNames.declared? d with
    | none => exact inv.variant _ _
    | some _ => exact inv.retain (inv.variant _ _) _
  split at step <;> try {cases step; exact inv}
  have valid := capture (path:=path) (pos:=i) safe (catalogWords (physical safe i))
  generalize Vive.Surface.Frame.CodeLookup.capture path lines i (Vive.Source.catalogWords lines[i]!.toSubstring) = d at step valid
  obtain ⟨_,bound,step⟩ := bind_ok step
  have valid := projected_rows valid (Vive.Core.Result.of_mapError bound)
  obtain ⟨_,qual,step⟩ := bind_ok step
  obtain ⟨⟨_,_⟩,dec,step⟩ := bind_ok step
  cases step
  exact inv.retain (declared inv (qualify_rows (located expanded valid) qual) dec) _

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
  change (match Prefix.advance {groups := p.groups, region := p.region} path rows p.stop with
      | .ok q => (q.groups.group? name, q.groups.namedRows? name)
      | .error issue => (none,some (Vive.Surface.Frame.NamedRows.invalid issue))).1 = some g at hit
  cases ready : Prefix.advance {groups := p.groups, region := p.region} path rows p.stop with
  | error e => rw [ready] at hit; cases hit
  | ok q => rw [ready] at hit; exact (advance (p:={groups := p.groups, region := p.region}) input old ready).1 name g hit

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
