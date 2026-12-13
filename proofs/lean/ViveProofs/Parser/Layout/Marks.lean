-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Parser.Layout.Sites
import ViveProofs.Parser.Terminal

/-! Fragment expansion marks a private root at its exact line, column
    and width. Renaming keeps any adjacent name characters and all sites. -/
namespace ViveProofs.Parser.Layout.Marks
open Vive.Surface
open Frame (LocalMark LocalMarks RowOrigin privateStem privateSymbol)
open Frame.Logical (privateTokens markedName)

def Authored (row : RowOrigin) (col : Nat) (m : LocalMark) :=
  ∃ scope, row.fragment = some scope ∧ scope.mark? row.changes (col-1) = some m

private theorem corner (h : row.privateMark? col text = some m) : Authored row col m := by
  simp [RowOrigin.privateMark?,Option.bind_eq_some,guard] at h
  obtain ⟨scope,found,_,hit,_⟩ := h
  exact ⟨scope,found,hit⟩

private theorem piece (h : (off,m) ∈ row.privateParts col i parts) : Authored row (col+off) m := by
  induction parts generalizing i with
  | nil => simp [RowOrigin.privateParts] at h
  | cons name names ih =>
    simp only [RowOrigin.privateParts] at h
    split at h
    · exact ih h
    · rcases List.mem_cons.mp h with eq | next
      · cases eq; exact corner ‹_›
      · exact ih next

theorem address (h : (off,m) ∈ row.privateMarks col text) : Authored row (col+off) m := by
  unfold RowOrigin.privateMarks at h
  split at h
  · simp at h
  split at h
  · cases List.mem_singleton.mp h
    have eq := (Option.filter_eq_some.mp ‹(row.privateMark? col text).filter _ = some m›).1
    exact corner eq
  split at h
  · simp at h
  · exact piece h

def marks (sites : Array RowOrigin) (t : Token) : LocalMarks :=
  (sites[t.line-1]?.map (·.privateMarks t.column t.text)).getD []

def Marked (sites : Array RowOrigin) (t : Token) (parts : LocalMarks) :=
  marks sites t = parts ∧ parts ≠ []

theorem Marked.origin (h : Marked sites t parts) (hit : (off,m) ∈ parts) :
    ∃ row, sites[t.line-1]? = some row ∧ Authored row (t.column+off) m := by
  rw [←h.1] at hit
  cases idx : sites[t.line-1]? with
  | none => simp [marks,idx] at hit
  | some row => exact ⟨row,rfl,address (by simpa [marks,idx] using hit)⟩

def token (sites : Array RowOrigin) (defer : Bool) (t : Token) :=
  markedName t (marks sites t) defer

@[simp] theorem whole (t : Token) :
    markedName t [(0,{width:=t.text.length})] defer = {t with text := privateSymbol t.text} := by
  simp [markedName,Id.run]

@[simp] theorem site : (token sites defer t).toSite = t.toSite := by
  unfold token markedName
  repeat' first | split | rfl

theorem map : privateTokens sites ts defer = ts.map (token sites defer) := by
  unfold privateTokens
  split
  · rename_i h
    have e : sites = #[] := by simpa using h
    rw [e]
    have same : token #[] defer = id := by funext t; simp [token,marks,markedName,Id.run]
    simp [same]
  · rfl

theorem item {i : Nat} : (privateTokens sites ts defer)[i]? = some u ↔ ∃ t, ts[i]? = some t ∧
    ((∃ parts, Marked sites t parts ∧ markedName t parts defer = u) ∨ marks sites t = [] ∧ t = u) := by
  rw [map, Array.getElem?_map, Option.map_eq_some']
  have eq (t : Token) : token sites defer t = u ↔
      (∃ parts, Marked sites t parts ∧ markedName t parts defer = u) ∨ marks sites t = [] ∧ t = u := by
    by_cases empty : marks sites t = []
    · simp [Marked,token,empty,markedName,Id.run]
    · simp [Marked,token,empty,and_assoc]
  simp only [eq]

theorem locations : Sites (Sites.From ts.toList) (privateTokens sites ts defer).toList := by
  rw [map,Array.toList_map]
  intro u mem
  obtain ⟨t,here,rfl⟩ := List.mem_map.mp mem
  exact ⟨t,here,site.symm⟩

theorem marker (end_ : EndMarker ts) : EndMarker (privateTokens sites ts defer) := by
  obtain ⟨t,last,eof⟩ := Option.map_eq_some'.mp end_
  have plain : "<eof>".length ≤ privateStem.length := by decide
  have no : marks sites t = [] := by
    unfold marks
    cases sites[t.line-1]? <;> simp [RowOrigin.privateMarks,eof,plain]
  simpa [EndMarker,map,Array.back?_map,last,token,no,markedName] using eof

end ViveProofs.Parser.Layout.Marks
