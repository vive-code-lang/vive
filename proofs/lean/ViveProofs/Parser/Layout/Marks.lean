-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Parser.Layout.Sites
import ViveProofs.Parser.Terminal

/-! Fragment expansion marks a private root at its exact line, column
    and width. Renaming keeps any adjacent name characters and all sites. -/
namespace ViveProofs.Parser.Layout.Marks
open Vive.Surface
open Frame (LocalMark RowOrigin privateStem privateSymbol)
open Frame.Logical (privateTokens)

def Marked (sites : Array RowOrigin) (t : Token) (mark : LocalMark) :=
  let width := mark.width
  ∃ row scope, sites[t.line-1]? = some row ∧ row.fragment = some scope ∧
    t.text.startsWith privateStem ∧ scope.mark? row.changes (t.column-1) = some mark ∧
    (width = t.text.length ∨ privateStem.length < width ∧ width < t.text.length ∧
      (t.text.toSubstring.drop width).all fun c => c.isAlphanum || c == '_')

private theorem mark_iff (sites : Array RowOrigin) (t : Token) (w : LocalMark) :
    sites[t.line-1]?.bind (·.privateMark? t.column t.text) = some w ↔ Marked sites t w := by
  by_cases eq : w.width = t.text.length <;>
    simp [eq,Marked,RowOrigin.privateMark?,Option.bind_eq_some,guard,and_assoc]

def renamed (t : Token) (m : LocalMark) (defer : Bool) :=
  if m.width != t.text.length then
    {t with text := privateSymbol (t.text.take m.width) ++ t.text.drop m.width}
  else match m.use with
    | .place => {t with text := privateSymbol t.text}
    | .label key => {t with text := privateSymbol t.text,role := .spelling key}
    | .member key => if defer then {t with text := key,role := .member (privateSymbol t.text)}
                     else {t with text := key}

@[simp] theorem whole (t : Token) :
    renamed t {width:=t.text.length} defer = {t with text := privateSymbol t.text} := by
  simp [renamed]

def token (sites : Array RowOrigin) (defer : Bool) (t : Token) :=
  match sites[t.line-1]?.bind (·.privateMark? t.column t.text) with
  | none => t
  | some m => renamed t m defer

@[simp] theorem site : (token sites defer t).toSite = t.toSite := by
  unfold token renamed
  repeat' first | split | rfl

theorem map : privateTokens sites ts defer = ts.map (token sites defer) := by
  unfold privateTokens
  split
  · rename_i h
    have e : sites = #[] := by simpa using h
    rw [e]
    have same : token #[] defer = id := by funext t; simp [token]
    simp [same]
  · rfl

theorem item {i : Nat} : (privateTokens sites ts defer)[i]? = some u ↔ ∃ t, ts[i]? = some t ∧
    ((∃ w, Marked sites t w ∧ renamed t w defer = u) ∨ (¬ ∃ w, Marked sites t w) ∧ t = u) := by
  rw [map, Array.getElem?_map, Option.map_eq_some']
  have eq (t : Token) : token sites defer t = u ↔
      (∃ w, Marked sites t w ∧ renamed t w defer = u) ∨ (¬ ∃ w, Marked sites t w) ∧ t = u := by
    simp only [←mark_iff,token]
    cases sites[t.line-1]?.bind (·.privateMark? t.column t.text) <;> simp
  simp only [eq]

theorem locations : Sites (Sites.From ts.toList) (privateTokens sites ts defer).toList := by
  rw [map,Array.toList_map]
  intro u mem
  obtain ⟨t,here,rfl⟩ := List.mem_map.mp mem
  exact ⟨t,here,site.symm⟩

theorem marker (end_ : EndMarker ts) : EndMarker (privateTokens sites ts defer) := by
  obtain ⟨t,last,eof⟩ := Option.map_eq_some'.mp end_
  have plain : "<eof>".startsWith privateStem = false := by decide
  have no : sites[t.line-1]?.bind (·.privateMark? t.column t.text) = none := by
    cases h : sites[t.line-1]?.bind (·.privateMark? t.column t.text) with
    | none => rfl
    | some w =>
      obtain ⟨_,_,_,_,key,_⟩ := (mark_iff sites t w).mp h
      simp [eof,plain] at key
  simpa [EndMarker,map,Array.back?_map,last,token,no] using eof

end ViveProofs.Parser.Layout.Marks
