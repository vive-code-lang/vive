-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Parser.Layout.Sites
import ViveProofs.Parser.Terminal
import ViveProofs.Text.Prefix

/-! Fragment expansion marks a private root at its exact line, column
    and width. Renaming keeps any adjacent name characters and all sites. -/
namespace ViveProofs.Parser.Layout.Marks
open Vive.Surface
open Frame (Replacement LocalMark LocalMarks RowOrigin privateStem privateSymbol)
open Frame.Logical (privateTokens markedName suppliedParts suppliedHole)

def Authored (row : RowOrigin) (col : Nat) (m : LocalMark) :=
  ∃ scope, row.fragment = some scope ∧
    (Frame.TokenOrigin.locate (some scope) row.changes (col-1)).mark? row = some m

private theorem corner (h : row.privateMark? col text = some m) : Authored row col m := by
  cases scope : row.fragment with
  | none => simp [RowOrigin.privateMark?,scope] at h
  | some origin =>
    simp [RowOrigin.privateMark?,scope,Option.bind_eq_some,guard] at h
    exact ⟨origin,scope,by simpa [RowOrigin.mark?,RowOrigin.token,scope] using h.2.1⟩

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
  unfold RowOrigin.privateMarks RowOrigin.marksAt at h
  split at h
  · simp at h
  rename_i live
  split at h
  · rename_i _ found
    cases List.mem_singleton.mp h
    have hit := (Option.filter_eq_some.mp found).1
    split at hit
    · cases e : row.fragment with
      | none => simp [e] at live
      | some scope => exact ⟨scope,e,by simpa [RowOrigin.mark?,RowOrigin.token,e] using hit⟩
    · cases hit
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

def issued (sites : Array RowOrigin) (t : Token) :=
  if sites[t.line-1]?.all (·.lexical t) then t else {t with lexical := false}

@[simp] theorem issued_site : (issued sites t).toSite = t.toSite := by
  unfold issued; split <;> rfl

@[simp] theorem issued_text : (issued sites t).text = t.text := by
  unfold issued; split <;> rfl

def token (sites : Array RowOrigin) (t : Token) :=
  markedName (issued sites t) (marks sites t) sites

@[simp] theorem whole (t : Token) :
    markedName t [(0,{width:=t.text.length})] = {t with text := privateSymbol t.text} := by
  simp [markedName,LocalMark.word?,LocalMark.token,Id.run]

@[simp] theorem supplied_site : (suppliedHole sites t).toSite = t.toSite := by
  unfold suppliedHole; dsimp only; repeat' first | rfl | split

@[simp] theorem supplied_text : (suppliedHole sites t).text = t.text := by
  unfold suppliedHole; dsimp only; repeat' first | rfl | split

@[simp] theorem supplied_nil : suppliedHole #[] t = t := by
  simp [suppliedHole,suppliedParts,Id.run]

/-- Every role projection sees the same replacement and source offset. -/
theorem map_lookup (read : α → β) (edits : List Replacement) (i : Nat)
    (literal : α) (choose : Nat → Nat → Nat → α) :
    read (Replacement.lookup edits i literal choose) =
      Replacement.lookup edits i (read literal) (fun a b j => read (choose a b j)) := by
  induction edits generalizing i with
  | nil => rfl
  | cons e rest ih =>
    simp only [Replacement.lookup]
    split
    · exact ih i
    · split
      · rfl
      · exact ih _

/-- Recover the inserted interval and the source position before
    earlier replacements moved it. -/
theorem replaced (hit : Replacement.lookup edits i none choose = some value) :
    ∃ before e after_, edits = before ++ e :: after_ ∧
      let x := before.foldl (fun n edit => edit.original n) i
      let j := after_.foldl (fun n edit => edit.original n) e.start
      e.start ≤ x ∧ x < e.start + e.inserted ∧ choose j e.removed (x-e.start) = some value := by
  induction edits generalizing i with
  | nil => cases hit
  | cons e rest ih =>
    rw [Replacement.lookup] at hit
    by_cases inside : e.start ≤ i ∧ i < e.start+e.inserted
    · simp only [if_neg (Nat.not_lt.mpr inside.1),if_pos inside.2] at hit
      exact ⟨[],e,rest,rfl,inside.1,inside.2,hit⟩
    · have again : Replacement.lookup rest (e.original i) none choose = some value := by
        by_cases left : i < e.start
        · simpa [left,Replacement.original] using hit
        · have right : ¬ i < e.start+e.inserted := by omega
          simpa [left,right] using hit
      obtain ⟨xs,k,ys,rfl,valid⟩ := ih again
      exact ⟨e::xs,k,ys,rfl,valid⟩

private theorem part (row : RowOrigin) (col : Nat) (text : String)
    (hit : (off,m) ∈ row.holesAt col text (row.token col)) :
    ∃ piece, row.suppliedHole? (col+off) piece = some m := by
  have more (xs : List Nat) (ok : (off,m) ∈ xs.filterMap fun i =>
      (row.suppliedHole? (col+i) (text.toSubstring.drop i)).map (i,·)) :
      ∃ piece, row.suppliedHole? (col+off) piece = some m := by
    obtain ⟨i,_,h⟩ := List.mem_filterMap.mp ok
    obtain ⟨_,e,eq⟩ := Option.map_eq_some'.mp h
    cases eq
    exact ⟨_,e⟩
  simp only [RowOrigin.holesAt] at hit
  split at hit
  · split at hit
    · exact more _ hit
    · cases hit
  · rename_i m' eq
    rcases List.mem_cons.mp hit with same | next
    · cases same
      exact ⟨text.toSubstring,eq⟩
    · split at next
      · exact more _ next
      · cases next

/-- Each public segment records a use of an authored hole or an
    earlier operand carrying its original mark at the same offset. -/
theorem supplied_origin (hit : (off,m) ∈ suppliedParts sites t) :
    ∃ row origin before e after_, sites[t.sourceLine-1]? = some row ∧
      row.fragment = some origin ∧ row.changes = before ++ e :: after_ ∧
      let i := before.foldl (fun n edit => edit.original n) (t.sourceColumn+off-1)
      let first := after_.foldl (fun n edit => edit.original n) e.start
      let hole := (origin.source.drop first).take e.removed
      let key := Frame.slotName hole
      e.start ≤ i ∧ i < e.start + e.inserted ∧
      ((∃ entry, origin.keys[key]? = some entry ∧ entry.holes.lookup (i-e.start) = some m) ∨
       (i = e.start ∧ Frame.Family.inBraces hole ∧ ∃ name, row.caller[key]? = some name ∧
          let private_ := (origin.keys[key]?).any (fun entry => !entry.declared && !entry.marks.isEmpty)
          m = {width := name.length, spelling? := if origin.copiesInput row || private_ then none else some key} ∧
          (m.spelling? = none → off+m.width ≤ t.text.length))) := by
  obtain ⟨row,site,hit⟩ : ∃ row : RowOrigin, sites[t.sourceLine-1]? = some row ∧
      (off,m) ∈ (row.holesAt t.sourceColumn t.text (row.token t.sourceColumn)).filter
        (fun (p : Nat × LocalMark) => p.2.spelling?.isSome || p.1+p.2.width ≤ t.text.length) := by
    cases site : sites[t.sourceLine-1]? with
    | none => simp [suppliedParts,Id.run,site] at hit
    | some row =>
      refine ⟨row,rfl,?_⟩
      simp only [suppliedParts,Id.run,bind,pure,site] at hit
      repeat' first | exact hit | contradiction | split at hit
  obtain ⟨hit,named⟩ := List.mem_filter.mp hit
  obtain ⟨piece,hit⟩ := part _ _ _ hit
  unfold RowOrigin.suppliedHole? RowOrigin.holeAt? at hit
  obtain ⟨origin,fragment,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some.mp hit
  rw [RowOrigin.token,Frame.TokenOrigin.locate,fragment,map_lookup (Frame.TokenOrigin.hole? row origin piece)] at hit
  obtain ⟨before,e,after_,changes,lo,hi,found⟩ := replaced hit
  simp only [Frame.TokenOrigin.hole?,Frame.sourceSlice,Text.window_eq] at found
  refine ⟨row,origin,before,e,after_,site,fragment,changes,lo,hi,?_⟩
  split at found
  · rename_i mark carried
    cases found
    exact Or.inl (Option.bind_eq_some.mp carried)
  · simp [Option.bind_eq_some,guard] at found
    obtain ⟨⟨offset,braced⟩,name,called,_,value⟩ := found
    refine Or.inr ⟨by omega,braced,name,called,?_,?_⟩
    · rw [←value]
      simp only [Frame.LocalRow.holeInput?]
      cases origin.copiesInput row <;> simp
    · intro unnamed
      simpa [unnamed] using named

/-- A supplied quote may be a whole component without an interpolation
    mark. The recorded assembly site licenses its new role. -/
def AssembledQuote (sites : Array RowOrigin) (t : Token) :=
  t.text.front = '`' ∧ t.role = .ordinary ∧
    sites ≠ #[] ∧ Frame.assemblyAt? sites t.toSite ≠ none

theorem supplied_mark (changed : suppliedHole sites t ≠ t) :
    (suppliedParts sites t ≠ [] ∨ AssembledQuote sites t) ∧
    suppliedHole sites t = {t with role := .composed (suppliedParts sites t)} := by
  unfold suppliedHole at changed ⊢
  dsimp only at changed ⊢
  split at changed <;> split at changed <;> try contradiction
  all_goals by_cases empty : suppliedParts sites t = [] <;> simp_all [AssembledQuote]

private theorem attach_site (t raw holes sites) :
    (Frame.Logical.withParts t raw holes sites).toSite = t.toSite := by
  unfold Frame.Logical.withParts
  split <;> rfl

private theorem marked_site : (markedName t ms sites).toSite = t.toSite := by
  unfold markedName
  dsimp only [Id.run]
  repeat' first | exact supplied_site | exact attach_site .. | split | rfl

@[simp] theorem site : (token sites t).toSite = t.toSite := by
  simp only [token,marked_site,issued_site]

private theorem marked_lexical : (markedName t ms sites).lexical = t.lexical := by
  have supplied : (suppliedHole sites t).lexical = t.lexical := by
    unfold suppliedHole; dsimp only; repeat' first | rfl | split
  have parts (a raw holes) : (Frame.Logical.withParts a raw holes sites).lexical = a.lexical := by
    unfold Frame.Logical.withParts; split <;> rfl
  unfold markedName
  dsimp only [Id.run]
  repeat' first | exact supplied | exact parts .. | split | rfl

/-- Renaming a private root cannot grant an operand grammatical authority. -/
theorem lexical : (token sites t).lexical = (t.lexical && sites[t.line-1]?.all (·.lexical t)) := by
  rw [token,marked_lexical]
  unfold issued
  cases sites[t.line-1]?.all (·.lexical t) <;> simp

theorem map : privateTokens sites ts = ts.map (token sites) := by
  unfold privateTokens
  split
  · rename_i h
    have e : sites = #[] := by simpa using h
    rw [e]
    have same : token #[] = id := by funext t; simp [token,issued,marks,markedName,Id.run]
    simp [same]
  · rfl

theorem item {i : Nat} : (privateTokens sites ts)[i]? = some u ↔ ∃ t, ts[i]? = some t ∧
    ((∃ parts, Marked sites t parts ∧ markedName (issued sites t) parts sites = u) ∨ marks sites t = [] ∧ suppliedHole sites (issued sites t) = u) := by
  rw [map, Array.getElem?_map, Option.map_eq_some']
  have eq (t : Token) : token sites t = u ↔
      (∃ parts, Marked sites t parts ∧ markedName (issued sites t) parts sites = u) ∨ marks sites t = [] ∧ suppliedHole sites (issued sites t) = u := by
    by_cases empty : marks sites t = []
    · simp [Marked,token,empty,markedName,Id.run]
    · simp [Marked,token,empty,and_assoc]
  simp only [eq]

theorem locations : Sites (Sites.From ts.toList) (privateTokens sites ts).toList := by
  rw [map,Array.toList_map]
  intro u mem
  obtain ⟨t,here,rfl⟩ := List.mem_map.mp mem
  exact ⟨t,here,site.symm⟩

theorem marker (end_ : EndMarker ts) : EndMarker (privateTokens sites ts) := by
  obtain ⟨t,last,eof⟩ := Option.map_eq_some'.mp end_
  have plain : "<eof>".length ≤ privateStem.length := by decide
  have no : marks sites t = [] := by
    unfold marks
    cases sites[t.line-1]? <;> simp [RowOrigin.privateMarks,RowOrigin.marksAt,eof,plain]
  simpa [EndMarker,map,Array.back?_map,last,token,no,markedName,Id.run] using eof

end ViveProofs.Parser.Layout.Marks
