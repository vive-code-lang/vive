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

def token (sites : Array RowOrigin) (t : Token) :=
  markedName t (marks sites t) sites

@[simp] theorem whole (t : Token) :
    markedName t [(0,{width:=t.text.length})] = {t with text := privateSymbol t.text} := by
  simp [markedName,LocalMark.word?,LocalMark.token,Id.run]

@[simp] theorem supplied_site : (suppliedHole sites t).toSite = t.toSite := by
  unfold suppliedHole; dsimp only; split <;> rfl

@[simp] theorem supplied_text : (suppliedHole sites t).text = t.text := by
  unfold suppliedHole; dsimp only; split <;> rfl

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

def InputKey (origin : Frame.LocalRow) (caller : Frame.Substitution.Bindings) (hole key : String) :=
  (origin.keys[hole]? = none ∧ caller.contains hole = false ∧ key = Frame.Family.unbraced hole) ∨
  ∃ entry, origin.keys[hole]? = some entry ∧ entry.declared ∧ key = hole

private theorem input_key (hit : origin.holeInput? caller hole = some key) : InputKey origin caller hole key := by
  cases e : origin.keys[hole]? with
  | none =>
    simp [Frame.LocalRow.holeInput?,e] at hit
    exact Or.inl ⟨e,hit.1.1,hit.2.symm⟩
  | some entry =>
    simp [Frame.LocalRow.holeInput?,e] at hit
    exact Or.inr ⟨entry,e,hit.1,hit.2.symm⟩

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

/-- Recording the use of a statement input changes neither its
    spelling nor its extent. -/
theorem passed_shape (r : RowOrigin) (src : Frame.TokenOrigin) (m : LocalMark) :
    (src.passed r m).width = m.width ∧ (src.passed r m).spelling? = m.spelling? := by
  simp only [Frame.TokenOrigin.passed,Id.run,bind,pure]
  repeat' first | exact ⟨rfl,rfl⟩ | split

/-- Each public segment records a use of an authored hole or an
    earlier operand carrying its original mark at the same offset. -/
theorem supplied_origin (hit : (off,m) ∈ suppliedParts sites t) :
    ∃ row origin before e after_, sites[t.sourceLine-1]? = some row ∧
      row.fragment = some origin ∧ row.changes = before ++ e :: after_ ∧
      let i := before.foldl (fun n edit => edit.original n) (t.sourceColumn+off-1)
      let first := after_.foldl (fun n edit => edit.original n) e.start
      let hole := (origin.source.drop first).take e.removed
      let key := Frame.Family.unbraced hole
      e.start ≤ i ∧ i < e.start + e.inserted ∧
      ∃ original : LocalMark, (row.token (t.sourceColumn+off)).passed row original = m ∧
      ((∃ entry, origin.keys.find? hole = some entry ∧ entry.holes.lookup (i-e.start) = some original) ∨
       (i = e.start ∧ Frame.Family.inBraces hole ∧ ∃ name,
         (∃ input, InputKey origin row.caller hole input ∧
            Frame.Family.explicit? row.caller input = some name ∧
            let pending? := origin.argumentScope row input name
            let spelling? := if pending?.isSome && origin.copiesInput row then none else some key
            original = row.deferMark hole {pending?,width := name.length,spelling?}) ∨
         (origin.holeInput? row.caller hole = none ∧
            Frame.Family.explicit? row.caller (if row.caller.contains hole then hole else key) = some name ∧
            original = {width:=name.length} ∧ off+original.width ≤ t.text.length))) := by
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
  obtain ⟨original,hit,pick⟩ := Option.map_eq_some'.mp hit
  rw [←pick] at named
  simp only [(passed_shape ..).1,(passed_shape ..).2] at named
  rw [RowOrigin.token,Frame.TokenOrigin.locate,fragment,map_lookup (Frame.TokenOrigin.hole? row origin piece)] at hit
  obtain ⟨before,e,after_,changes,lo,hi,found⟩ := replaced hit
  simp only [Frame.TokenOrigin.hole?,Frame.sourceSlice,Text.window_eq] at found
  refine ⟨row,origin,before,e,after_,site,fragment,changes,lo,hi,original,pick,?_⟩
  split at found
  · rename_i mark carried
    cases found
    exact Or.inl (Option.bind_eq_some.mp (Option.filter_eq_some.mp carried).1)
  · simp [Option.bind_eq_some,guard] at found
    obtain ⟨⟨offset,braced⟩,name,called,_,value⟩ := found
    refine Or.inr ⟨by omega,braced,name,?_⟩
    cases h : origin.holeInput? row.caller _ with
    | some input =>
      simp only [h,Option.map_some,Option.getD_some] at called value
      refine .inl ⟨input,input_key h,called,?_⟩
      simpa using value.symm
    | none =>
      simp only [h,Option.map_none,Option.getD_none] at called value
      have exactMark (key) : row.deferMark key {width:=name.length} = {width:=name.length} := by
        unfold RowOrigin.deferMark
        split <;> simp
      change row.deferMark _ {width:=name.length} = original at value
      rw [exactMark] at value
      exact .inr ⟨rfl,called,value.symm,by simpa [←value] using named⟩

/-- An ordinary syntax input keeps its text. The new role consists
    of its supplied segments when there is no private place. -/
theorem supplied_mark (changed : suppliedHole sites t ≠ t) :
    suppliedParts sites t ≠ [] ∧
    suppliedHole sites t = {t with role := .composed (suppliedParts sites t)} := by
  cases eq : suppliedParts sites t <;> simp_all [suppliedHole]

private theorem attach_site (t raw holes sites) :
    (Frame.Logical.withParts t raw holes sites).toSite = t.toSite := by
  unfold Frame.Logical.withParts
  split <;> rfl

@[simp] theorem site : (token sites t).toSite = t.toSite := by
  unfold token markedName
  dsimp only [Id.run]
  repeat' first | exact supplied_site | exact attach_site .. | split | rfl

theorem map : privateTokens sites ts = ts.map (token sites) := by
  unfold privateTokens
  split
  · rename_i h
    have e : sites = #[] := by simpa using h
    rw [e]
    have same : token #[] = id := by funext t; simp [token,marks,markedName,Id.run]
    simp [same]
  · rfl

theorem item {i : Nat} : (privateTokens sites ts)[i]? = some u ↔ ∃ t, ts[i]? = some t ∧
    ((∃ parts, Marked sites t parts ∧ markedName t parts sites = u) ∨ marks sites t = [] ∧ suppliedHole sites t = u) := by
  rw [map, Array.getElem?_map, Option.map_eq_some']
  have eq (t : Token) : token sites t = u ↔
      (∃ parts, Marked sites t parts ∧ markedName t parts sites = u) ∨ marks sites t = [] ∧ suppliedHole sites t = u := by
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
