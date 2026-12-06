-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Parser.Layout.Sites
import ViveProofs.Parser.Terminal

/-! Fragment expansion marks a name at its exact line, column and
    length. Renaming that occurrence preserves all token sites. -/
namespace ViveProofs.Parser.Layout.Marks
open Vive.Surface
open Frame (RowOrigin privateStem privateSymbol)
open Frame.Logical (privateTokens)

def Marked (sites : Array RowOrigin) (t : Token) :=
  t.text.startsWith privateStem ∧
    ∃ row, sites[t.line-1]? = some row ∧ row.marked t.column t.text.length

def token (sites : Array RowOrigin) (t : Token) :=
  if t.text.startsWith privateStem && sites[t.line-1]?.any (·.marked t.column t.text.length)
  then {t with text := privateSymbol t.text} else t

@[simp] theorem site : (token sites t).toSite = t.toSite := by unfold token; split <;> rfl

theorem map : privateTokens sites ts = ts.map (token sites) := by
  unfold privateTokens
  split
  · rename_i h
    have e : sites = #[] := by simpa using h
    rw [e]
    have same : token #[] = id := by funext t; simp [token]
    simp [same]
  · apply Array.map_congr_left
    intro t _
    unfold token
    cases sites[t.line-1]? with
    | none => simp
    | some row => cases f : row.fragment <;> simp [RowOrigin.marked,f]

theorem item {i : Nat} : (privateTokens sites ts)[i]? = some u ↔ ∃ t, ts[i]? = some t ∧
    ((Marked sites t ∧ {t with text := privateSymbol t.text} = u) ∨ (¬Marked sites t ∧ t = u)) := by
  rw [map, Array.getElem?_map, Option.map_eq_some']
  have eq (t : Token) : token sites t = u ↔
      (Marked sites t ∧ {t with text := privateSymbol t.text} = u) ∨ (¬Marked sites t ∧ t = u) := by
    unfold token Marked
    cases sites[t.line-1]? <;> simp
    split <;> simp_all
  simp only [eq]

theorem locations : Sites (Sites.From ts.toList) (privateTokens sites ts).toList := by
  rw [map,Array.toList_map]
  intro u mem
  obtain ⟨t,here,rfl⟩ := List.mem_map.mp mem
  exact ⟨t,here,site.symm⟩

theorem marker (end_ : EndMarker ts) : EndMarker (privateTokens sites ts) := by
  obtain ⟨t,last,eof⟩ := Option.map_eq_some'.mp end_
  have plain : "<eof>".startsWith privateStem = false := by decide
  simp [EndMarker,map,Array.back?_map,last,token,eof,plain]

end ViveProofs.Parser.Layout.Marks
