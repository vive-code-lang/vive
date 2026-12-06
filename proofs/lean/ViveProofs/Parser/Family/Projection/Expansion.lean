-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Pass
import ViveProofs.Parser.Family.Body.Boundary
import ViveProofs.Parser.Family.Lookup.Expand
import ViveProofs.Parser.Family.Projection.Order
import ViveProofs.Parser.Family.Projection.Rows

namespace ViveProofs.Parser.Family.Projection
open Vive.Source (tokens)
open Vive.Surface.Frame Vive.Surface.Frame.CodeProjection
open Vive.Core.Result (bind_ok)

def closing (r : String) := !r.front.isWhitespace && tokens r == ["end"]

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

/-- A requested lookup has the ordinary plan on the projected schema and rows. -/
def Intro (path : String) (words : List String) (number : Nat) (types : ColumnTypes) (data intro_ : Array ExpandedRow) :=
  let header : ExpandedRow := ⟨String.intercalate " " words,{number}⟩
  if (words.drop 2).contains "lookup" then
    ∃ labels : Array String, Lookup.Expansion (Lookup.block path ((#[header] ++ data).map (·.text)) 0 (Thunk.pure types))
      labels.toList ∧ intro_ = labels.map fun text => {header with text}
  else intro_ = #[header]

def Expansion (path : String) (lines : Array String) (pos : Nat)
    (previous : Array ExpandedRow) (books index : Prefix) (after_ : Nat) (out : List ExpandedRow) :=
  ∃ stop schema rest expanded, ∃ entries intro_ : Array ExpandedRow,
    Body.Until lines closing (pos+1) stop ∧ stop < lines.size ∧ after_ = stop+1 ∧
    Schema (content lines pos stop) schema rest ∧ (index.types.words (tokens schema.text)).head? = some "columns" ∧
    (index.types.words (tokens schema.text)).tail.any (·.contains ':') ∧
    books.advance path previous = .ok index ∧ index.stop = previous.size ∧
    Rows index.codes path lines {} (indent schema) (if lexical rest then rest.drop 1 else rest) expanded ∧
    (if lexical rest then Ordered expanded entries.toList else entries.toList = expanded) ∧
    let data := (#[schema] ++ entries).push ⟨"end",{number:=stop+1}⟩
    Intro path ((tokens lines[pos]!).drop 1) (pos+1) index.types data intro_ ∧ out = intro_.toList ++ data.toList

private theorem advanced {books : Prefix} (h : books.advance path previous = .ok index) :
    index.stop = previous.size := by
  unfold Prefix.advance at h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  rfl

private theorem mapped {e : Except String α} (h : e.mapError f = .ok x) : e = .ok x := by
  cases e <;> simp [Except.mapError] at h ⊢
  exact h

theorem expanded (h : CodeProjection.expand path lines pos previous books = .ok out) :
    Expansion path lines pos previous books out.books out.next out.rows.toList := by
  let stop := FamilyBody.next lines closing (pos+1)
  unfold CodeProjection.expand at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i live
  split at h <;> try contradiction
  rename_i schema rest src
  have collected : Schema (content lines pos stop) schema rest := schema_iff.mp src
  obtain ⟨index,indexed,h⟩ := bind_ok h
  split at h <;> try contradiction
  rename_i fields
  simp only [pure_bind] at h
  obtain ⟨raw,made,h⟩ := bind_ok h
  have inBounds (r : ExpandedRow) (h : r ∈ (if lexical rest then rest.drop 1 else rest)) :
      r.origin.number-1 < lines.size := by
    have present : r ∈ rest := by split at h <;> first | exact h | exact List.mem_of_mem_drop h
    obtain ⟨i,hi,rfl⟩ := member (collected.entry present)
    simpa [original] using hi
  obtain ⟨ys,each,eq⟩ := emitted made inBounds
  have rows : raw.toList = ys := eq
  rw [← rows] at each
  let entries := if lexical rest then byName raw else raw
  let data := (#[schema] ++ entries).push ⟨"end",{number:=stop+1}⟩
  have done (i : Array ExpandedRow) (title : Intro path ((tokens lines[pos]!).drop 1) (pos+1) index.types data i) :
      Expansion path lines pos previous books index (stop+1) (i ++ data).toList := by
    refine ⟨stop,schema,rest,raw.toList,entries,i,Body.until_next ..,live,rfl,
      collected,?_,?_,indexed,advanced indexed,each,?_,title,Array.toList_append⟩
    · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp fields).1
    · exact (Bool.and_eq_true_iff.mp fields).2
    · by_cases order : lexical rest
      · simpa [entries,order] using ordered raw
      · simp [entries,order]
  split at h
  next lookup =>
    obtain ⟨labels,ok,h⟩ := bind_ok h
    cases h
    apply done
    simp only [Intro,lookup,↓reduceIte]
    refine ⟨labels,Lookup.expand_iff.mp ?_,rfl⟩
    exact mapped ok
  next plain =>
    cases h
    apply done
    unfold Intro
    rw [if_neg plain]

end ViveProofs.Parser.Family.Projection
