-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Parser.Layout.Sites
import ViveProofs.Parser.Terminal

/-! Fragment expansion marks a private root at its exact line, column
    and width. Renaming keeps any adjacent name characters and all sites. -/
namespace ViveProofs.Parser.Layout.Marks
open Vive.Surface
open Frame (RowOrigin privateStem privateSymbol)
open Frame.Logical (privateTokens)

def Marked (sites : Array RowOrigin) (t : Token) (width : Nat) :=
  ∃ row scope, sites[t.line-1]? = some row ∧ row.fragment = some scope ∧
    t.text.startsWith privateStem ∧ scope.width? row.changes (t.column-1) = some width ∧
    (width = t.text.length ∨ privateStem.length < width ∧ width < t.text.length ∧
      (t.text.toSubstring.drop width).all fun c => c.isAlphanum || c == '_')

private theorem width_iff (sites : Array RowOrigin) (t : Token) (w : Nat) :
    sites[t.line-1]?.bind (·.privateWidth? t.column t.text) = some w ↔ Marked sites t w := by
  by_cases eq : w = t.text.length <;>
    simp [eq,Marked,RowOrigin.privateWidth?,Option.bind_eq_some,guard,and_assoc]

def renamed (t : Token) (width : Nat) :=
  let name := if width == t.text.length then privateSymbol t.text
              else privateSymbol (t.text.take width) ++ t.text.drop width
  {t with text := name}

@[simp] theorem whole (t : Token) : renamed t t.text.length = {t with text := privateSymbol t.text} := by
  simp [renamed]

def token (sites : Array RowOrigin) (t : Token) :=
  match sites[t.line-1]?.bind (·.privateWidth? t.column t.text) with
  | none => t
  | some width => renamed t width

@[simp] theorem site : (token sites t).toSite = t.toSite := by unfold token; split <;> rfl

theorem map : privateTokens sites ts = ts.map (token sites) := by
  unfold privateTokens
  split
  · rename_i h
    have e : sites = #[] := by simpa using h
    rw [e]
    have same : token #[] = id := by funext t; simp [token]
    simp [same]
  · rfl

theorem item {i : Nat} : (privateTokens sites ts)[i]? = some u ↔ ∃ t, ts[i]? = some t ∧
    ((∃ w, Marked sites t w ∧ renamed t w = u) ∨ (¬ ∃ w, Marked sites t w) ∧ t = u) := by
  rw [map, Array.getElem?_map, Option.map_eq_some']
  have eq (t : Token) : token sites t = u ↔
      (∃ w, Marked sites t w ∧ renamed t w = u) ∨ (¬ ∃ w, Marked sites t w) ∧ t = u := by
    simp only [←width_iff,token]
    cases sites[t.line-1]?.bind (·.privateWidth? t.column t.text) <;> simp
  simp only [eq]

theorem locations : Sites (Sites.From ts.toList) (privateTokens sites ts).toList := by
  rw [map,Array.toList_map]
  intro u mem
  obtain ⟨t,here,rfl⟩ := List.mem_map.mp mem
  exact ⟨t,here,site.symm⟩

theorem marker (end_ : EndMarker ts) : EndMarker (privateTokens sites ts) := by
  obtain ⟨t,last,eof⟩ := Option.map_eq_some'.mp end_
  have plain : "<eof>".startsWith privateStem = false := by decide
  have no : sites[t.line-1]?.bind (·.privateWidth? t.column t.text) = none := by
    cases h : sites[t.line-1]?.bind (·.privateWidth? t.column t.text) with
    | none => rfl
    | some w =>
      obtain ⟨_,_,_,_,key,_⟩ := (width_iff sites t w).mp h
      simp [eof,plain] at key
  simpa [EndMarker,map,Array.back?_map,last,token,no] using eof

end ViveProofs.Parser.Layout.Marks
