-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Pass
import ViveProofs.Parser.Family.Body.Boundary
import ViveProofs.Parser.Family.Lookup.Expand
import ViveProofs.Parser.Family.Projection.Order
import ViveProofs.Parser.Family.Projection.Contribution

namespace ViveProofs.Parser.Family.Projection
open Vive.Source (tokens)
open Vive.Surface.Frame Vive.Surface.Frame.CodeProjection
open Vive.Core.Result (bind_ok of_mapError)

abbrev Layout := Option (List String)

def layoutAt (lines : Array String) (pos : Nat) :=
  layoutOf (rawHeader lines pos)

def closing (r : String) := Vive.Source.Rows.topLevel r.toSubstring

private theorem header_eq : rawHeader lines pos = (Vive.Source.catalogWords lines[pos]!.toSubstring).drop 1 := by
  unfold rawHeader
  rw [getElem!_def]
  cases lines[pos]? <;> rfl

def content (lines : Array String) (pos stop : Nat) : List ExpandedRow :=
  ((lines.extract (pos+1) stop).toList.zipIdx (pos+2)).filterMap fun (text,number) =>
    if !FamilyBody.content text then none else some {text,origin:={number}}

open Vive.Surface.Frame.FamilyPass (original)

theorem member (mem : row ∈ content lines pos stop) :
    ∃ i, ∃ hi : i < lines.size, row = original (i+1) lines[i] := by
  obtain ⟨⟨s,n⟩,hit,eq⟩ := List.mem_filterMap.mp mem
  dsimp only at eq
  split at eq <;> try contradiction
  obtain ⟨j,idx⟩ := List.mem_iff_getElem?.mp hit
  rw [List.getElem?_zipIdx] at idx
  obtain ⟨_,source,rfl_⟩ := Option.map_eq_some.mp idx
  cases rfl_
  obtain ⟨live,rfl⟩ := List.getElem?_eq_some_iff.mp source
  have bound : pos+1+j < lines.size := by simp at live; omega
  refine ⟨_,bound,?_⟩
  cases eq
  simp [original,show pos+2+j=pos+1+j+1 by omega]

/-- Only the indented prefix beneath a bare header supplies fields.
    The ordinary column reader receives them in their authored order. -/
def Schema (input : List ExpandedRow) (schema : ExpandedRow) (rest : List ExpandedRow) :=
  ∃ head rows, input = head :: rows ∧
    if tokens head.text = ["columns"] then
      let child := fun r => indent r > indent head
      let words := (rows.takeWhile child).flatMap fun r => tokens r.text
      schema = {head with text := head.text ++ " " ++ String.intercalate " " words} ∧ rest = rows.dropWhile child
    else schema = head ∧ rest = rows

theorem schema_iff : collectColumns input = schema :: rest ↔ Schema input schema rest := by
  constructor
  · intro ok
    cases input with
    | nil => simp [collectColumns] at ok
    | cons head rows =>
      refine ⟨head,rows,rfl,?_⟩
      by_cases bare : tokens head.text = ["columns"] <;> simp [collectColumns,bare] at ok ⊢ <;>
        exact ⟨ok.1.symm,ok.2.symm⟩
  · rintro ⟨head,rows,rfl,parts⟩
    by_cases bare : tokens head.text = ["columns"] <;> simp [collectColumns,bare] at parts ⊢ <;>
      exact ⟨parts.1.symm,parts.2.symm⟩

theorem Schema.entry (h : Schema input schema rest) (hit : row ∈ rest) : row ∈ input := by
  obtain ⟨head,rows,rfl,fields⟩ := h
  apply List.mem_cons_of_mem
  split at fields
  · rw [fields.2] at hit
    exact List.dropWhile_subset _ hit
  · rwa [fields.2] at hit

theorem Schema.site (h : Schema (content lines pos stop) schema rest) :
    ∃ i, i < lines.size ∧ schema.origin = {number:=i+1} := by
  obtain ⟨head,rows,where_,values⟩ := h
  obtain ⟨i,hi,raw⟩ := member (row:=head) (lines:=lines) (pos:=pos) (stop:=stop) (by rw [where_]; simp)
  refine ⟨i,hi,?_⟩
  split at values <;> rw [values.1,raw] <;> rfl

def lexical (rest : List ExpandedRow) :=
  rest.head?.any fun row => tokens row.text == ["order","by","name"]

def fields (schema : ExpandedRow) (layout : Layout) :=
  layout.getD (tokens schema.text)

def attributes (schema : ExpandedRow) (layout : Layout) :=
  (fields schema layout).head? == some "columns"

def candidates (input : List ExpandedRow) (attributes : Bool) (rest : List ExpandedRow) :=
  if attributes then rest else input

def inputs (rows : List ExpandedRow) := if lexical rows then rows.drop 1 else rows

theorem Schema.candidate (h : Schema input schema rest) (hit : row ∈ inputs (candidates input attrs rest)) :
    row ∈ input := by
  unfold inputs at hit
  have mem : row ∈ candidates input attrs rest := by
    split at hit <;> first | exact hit | exact List.mem_of_mem_drop hit
  unfold candidates at mem
  split at mem <;> first | exact mem | exact h.entry mem

def headerRows (attrs : Bool) (schema : ExpandedRow) := if attrs then #[schema] else #[]

def dataRows (layout : Layout) (attrs : Bool) (schema : ExpandedRow) (entries : Array ExpandedRow) :=
  if layout.isSome then entries else headerRows attrs schema ++ entries

/-- A requested lookup has the ordinary plan on the projected schema and rows. -/
def Intro (path : String) (words : List String) (exported : Bool) (number : Nat) (data intro_ : Array ExpandedRow) :=
  let header : ExpandedRow := ⟨String.intercalate " " (published words exported),{number}⟩
  if ((Vive.Source.codeParts words).1.drop 2).contains "lookup" then
    ∃ labels : Array String, Lookup.Expansion (Lookup.block path ((#[header] ++ data).map (·.text)) 0)
      labels.toList ∧ intro_ = labels.map fun text => {header with text}
  else intro_ = #[header]

def Contributions (grouped : Bool) (path : String) (fs : TemplateScope) (books : Codes) (lines : Array String)
    (margin : Nat) (source expanded : List ExpandedRow) (scope : FamilyOutput.InstanceScope) (move : RowOrigin → RowOrigin) :=
  ∃ bound raw : Array ExpandedRow, Rows grouped books path lines (continuations source) scope none margin source bound.toList ∧
    materialize grouped path fs books lines (continuations source) move bound = .ok raw ∧ expanded = raw.toList

def Expansion (path : String) (lines : Array String) (pos : Nat)
    (previous : Array ExpandedRow) (fs : TemplateScope) (books index : Prefix) (after_ : Nat) (out : List ExpandedRow)
    (scope : FamilyOutput.InstanceScope := {}) (move : RowOrigin → RowOrigin := id) :=
  ∃ stop schema rest expanded, ∃ entries intro_ : Array ExpandedRow,
    let layout := layoutAt lines pos
    let attrs := attributes (bindColumns scope schema) layout
    let selected := candidates (content lines pos stop) (attrs && layout.isNone) rest
    Body.UntilStart lines closing (pos+1) stop ∧ stop ≤ lines.size ∧ after_ = stop ∧
    Schema (content lines pos stop) schema rest ∧ (attrs → (fields (bindColumns scope schema) layout).tail.any (·.contains ':')) ∧
    books.advance path previous = .ok index ∧ index.stop = previous.size ∧
    Contributions ((Vive.Surface.Frame.CodeProjection.rawHeader lines pos).head? != some "table") path fs index.codes lines (indent schema) (inputs selected) expanded scope move ∧
    (if lexical selected then Ordered expanded entries.toList else entries.toList = expanded) ∧
    let data := dataRows layout attrs (bindColumns scope schema) entries
    Intro path ((Vive.Source.catalogWords lines[pos]!.toSubstring).drop 1) (Vive.Source.RowHead.begins lines[pos]!.toSubstring ["pub"]) (pos+1) data intro_ ∧ out = intro_.toList ++ data.toList

private theorem advanced {books : Prefix} (h : books.advance path previous = .ok index) :
    index.stop = previous.size := by
  unfold Prefix.advance at h
  dsimp only at h
  split at h
  · cases h
    rfl
  simp only [pure_bind] at h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  rfl

attribute [local irreducible] Vive.Source.RowHead.after?

theorem expanded (h : CodeProjection.expand path lines pos previous books fs scope move = .ok out) :
    Expansion path lines pos previous fs books out.books out.next out.rows.toList scope move := by
  let layout := layoutAt lines pos
  let stop := FamilyBody.nextStart lines closing (pos+1)
  unfold CodeProjection.expand at h
  dsimp only at h
  change (if h : stop ≤ lines.size then _ else _) = (Except.ok out : Except String _) at h
  have live : stop ≤ lines.size := by
    by_cases bound : stop ≤ lines.size
    · exact bound
    · rw [dif_neg bound] at h; contradiction
  rw [dif_pos live] at h
  split at h <;> try contradiction
  rename_i schema rest src
  have collected : Schema (content lines pos stop) schema rest := schema_iff.mp src
  obtain ⟨index,indexed,h⟩ := bind_ok h
  split at h <;> try contradiction
  rename_i typed
  simp only [pure_bind] at h
  obtain ⟨bound,made,h⟩ := bind_ok h
  obtain ⟨raw,prepared,h⟩ := bind_ok h
  let attrs := attributes (bindColumns scope schema) layout
  let selected := candidates (content lines pos stop) (attrs && layout.isNone) rest
  have inBounds (r : ExpandedRow) (h : r ∈ inputs selected) :
      r.origin.number-1 < lines.size := by
    obtain ⟨i,hi,rfl⟩ := member (collected.candidate h)
    simpa [original] using hi
  rw [headers_eq] at made
  obtain ⟨ys,each,eq⟩ := emitted (of_mapError made) inBounds
  have rows : bound.toList = ys := eq
  rw [← rows] at each
  let entries := if lexical selected then byName raw else raw
  let data := dataRows layout attrs (bindColumns scope schema) entries
  have done (i : Array ExpandedRow) (title : Intro path (rawHeader lines pos) (Vive.Source.RowHead.begins lines[pos]!.toSubstring ["pub"]) (pos+1) data i) :
      Expansion path lines pos previous fs books index stop (i ++ data).toList scope move := by
    rw [header_eq] at title
    refine ⟨stop,schema,rest,raw.toList,entries,i,Body.until_start ..,live,rfl,
      collected,?_,indexed,advanced indexed,⟨bound,raw,each,prepared,rfl⟩,?_,title,Array.toList_append⟩
    · simpa [attributes,fields,layoutAt,layout] using typed
    · change (if lexical selected then _ else _)
      by_cases order : lexical selected
      · simpa [entries,order] using ordered raw
      · simp [entries,order]
  split at h
  next lookup =>
    obtain ⟨labels,ok,h⟩ := bind_ok h
    cases h
    apply done
    simp only [Intro,lookup,↓reduceIte]
    refine ⟨labels,Lookup.expand_iff.mp ?_,rfl⟩
    exact of_mapError ok
  next plain =>
    cases h
    apply done
    unfold Intro
    rw [if_neg plain]

open FamilyOutput (Writer)

def sourceRows (body : FamilyBody) (i stop : Nat) (header : String) :=
  (body.rows.extract i stop).set! 0 header

theorem rowAt (live : j < (sourceRows body i stop title).size) :
    ∃ hi : i+j < body.rows.size, (sourceRows body i stop title)[j] =
      if 0 = j then title else body.rows[i+j] := by
  have index : j < (body.rows.extract i stop).size := by
    simpa [sourceRows,Array.set!_eq_setIfInBounds] using live
  refine ⟨by rw [Array.size_extract] at index; omega,?_⟩
  simp only [sourceRows,Array.set!_eq_setIfInBounds,Array.getElem_setIfInBounds index,Array.getElem_extract]

/-- A template binds the header once. Its unrendered members and enclosing
    argument origins enter the ordinary projection relation. -/
theorem nested {w : Writer} (ok : w.project body env i stop = .ok out) :
    ∃ header, body.expandRow w.path i env.values = .ok header ∧
    let lines := sourceRows body i stop header.text
    let scope := {env with source? := env.source?.map fun entry => (entry.1,lines)}
    ∃ index last rows, Expansion w.root lines 0 #[] w.templates {groups:=w.codes} index last rows scope (w.relocate (body.first+i)) ∧
      out.toList = rows.map (w.projected body env i header) := by
  unfold Writer.project at ok
  obtain ⟨header,read,ok⟩ := bind_ok ok
  obtain ⟨result,project_,ok⟩ := bind_ok ok
  cases ok
  exact ⟨header,read,_,_,_,expanded project_,Array.toList_map⟩

end ViveProofs.Parser.Family.Projection
