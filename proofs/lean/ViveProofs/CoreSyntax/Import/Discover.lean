-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Group

/-! The dependency list of a physical document contains each
    authored file import, in order, on its original source row.
    A pre-parsed module supplies its own ordered declarations. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (fileImports FileImport Module Declaration fileGroupDirective fileGroup? Catalog catalogAt?)
open Vive.Source.Comments (hidden)
open Vive.Source.Rows (all Cursor Row)
open File (Authored Document Trace)

theorem fromRow_iff (src : Authored text r) (visible : ¬Comments.Masked text r.number) :
    FileImport.fromRow r = some dep ↔ Written text r dep := by
  unfold FileImport.fromRow
  constructor
  · intro hit
    split at hit
    · cases read : Vive.Source.PathLiteral.read (Vive.Source.lineTokens r.slice) with
      | error _ => simp [read,Except.toOption] at hit
      | ok ws =>
        simp only [read,Except.toOption,bind,Option.bind] at hit
        exact ⟨visible,_,(src.words _).mp rfl,ws,read,(form_iff _).mp hit⟩
    · cases hit
  · intro w
    rw [if_pos (w.prefix src)]
    obtain ⟨_,ws,lex,_,read,form⟩ := w
    rw [(src.words ws).mpr lex,read]
    exact (form_iff _).mpr form

/-- A quoted file name contributes the decoded path on its original row. -/
theorem quoted_file (src : Authored text r) (visible : ¬Comments.Masked text r.number)
    (lex : Unicode.Sentence r.slice.toString.toList ["import",raw])
    (start : raw.startsWith "\"") (json : (Lean.Json.parse raw).bind Lean.Json.getStr? = .ok name)
    (valid : Path name) : FileImport.fromRow r = some ⟨name,none,r.number,.plain⟩ := by
  apply (fromRow_iff src visible).mpr
  refine ⟨visible,_,lex,["import",name],?_,.direct valid⟩
  change Vive.Source.PathLiteral.quoted raw = .ok name at json
  simp [Vive.Source.PathLiteral.read,Vive.Source.PathLiteral.operand,start,json,
    Except.mapError,bind,Except.bind,pure,Except.pure]
  rfl

inductive Select (read : α → β → Prop) : List α → List β → Prop where
  | nil : Select read [] []
  | skip (h : ∀ dep, ¬read r dep) (tail : Select read rows rest) : Select read (r::rows) rest
  | keep (h : read r dep) (tail : Select read rows rest) : Select read (r::rows) (dep::rest)

private theorem select_iff (pick : α → Option β) (read : α → β → Prop) (rows : List α)
    (one : ∀ r ∈ rows, ∀ d, pick r = some d ↔ read r d) : rows.filterMap pick = deps ↔ Select read rows deps := by
  induction rows generalizing deps with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons r rows ih =>
    have first := one r (by simp)
    have rest {ds} := ih (deps := ds) (fun a h => one a (by simp [h]))
    constructor
    · rintro rfl
      cases hit : pick r with
      | none =>
        simp only [List.filterMap_cons,hit]
        exact .skip (by simp [←first,hit]) (rest.mp rfl)
      | some d =>
        simp only [List.filterMap_cons,hit]
        exact .keep ((first d).mp hit) (rest.mp rfl)
    · intro h
      cases h with
      | skip no after =>
        have e : pick r = none := by
          cases hit : pick r with
          | none => rfl
          | some d => exact (no _ ((first _).mp hit)).elim
        simp [e,rest.mpr after]
      | keep some_ after => simp [(first _).mpr some_,rest.mpr after]

def Grouped (text : String) (r : Row) (deps : List FileImport) :=
  ¬Comments.Masked text r.number ∧ fileGroupDirective r.slice ∧
  ∃ ws, Unicode.Sentence r.slice.toString.toList ws ∧ WrittenGroup r.number ws deps

def Batch (text : String) (r : Row) (deps : List FileImport) :=
  (∃ d, Written text r d ∧ deps = [d]) ∨ Grouped text r deps

theorem Batch.number (h : Batch text r deps) (mem : d ∈ deps) : d.line = r.number := by
  rcases h with ⟨single,h,rfl⟩ | ⟨_,_,_,_,_,_,group⟩
  · rw [List.mem_singleton.mp mem]; exact h.number
  · exact group.number mem

private theorem disjoint (src : Authored text r) (s : Written text r d) (g : Grouped text r deps) : False := by
  obtain ⟨_,_,lex,_,read,shape⟩ := s
  obtain ⟨_,_,_,group,_,other,form⟩ := g
  rw [←(src.words _).mpr lex] at read
  rw [←(src.words _).mpr group] at other
  have eq := Except.ok.inj (read.symm.trans other)
  cases shape <;> cases form <;> simp at eq

def pick (text : String) (r : Row) :=
  if (hidden text).contains r.number then none else (FileImport.batch? r).map Array.toList

theorem batch_iff (src : Authored text r) : pick text r = some deps ↔ Batch text r deps := by
  unfold pick
  by_cases masked : (hidden text).contains r.number
  · simp [masked,Batch,Written,Grouped,←Comments.hidden_iff]
  rw [if_neg masked]
  have visible : ¬Comments.Masked text r.number := mt (Comments.hidden_iff text).mpr masked
  let g := if fileGroupDirective r.slice then fileGroup? r else none
  have group (ds) : g.map Array.toList = some ds ↔ Grouped text r ds := by
    unfold g Grouped
    simp only [←src.words,exists_eq_left',visible,not_false_eq_true,true_and,←group_iff]
    cases fileGroupDirective r.slice <;> simp
  change (g <|> (FileImport.fromRow r).map (fun d => #[d])).map Array.toList = some deps ↔ _
  unfold Batch
  cases hit : g with
  | none =>
    simp only [←group,hit,Option.map_none,reduceCtorEq,or_false,←fromRow_iff src visible]
    cases FileImport.fromRow r <;> simp [eq_comm]
  | some ds =>
    have ok : Grouped text r ds.toList := (group _).mp (by simp [hit])
    have no (d) : ¬Written text r d := fun h => disjoint src h ok
    simp [←group,hit,no]

/-- An explicit end is consumed. A dedent can carry another declaration,
    including an import on the very next row. -/
def outside (text : String) : Option Catalog → List Row → List Row
  | _, [] => []
  | codes, r::rs =>
    if (hidden text).contains r.number then outside text codes rs
    else match Catalog.position codes r.slice with
      | .member => outside text codes rs
      | .terminator => outside text none rs
      | .outside => r :: outside text (catalogAt? r.slice) rs

theorem outside_sublist (text : String) (rows : List Row) (codes : Option Catalog) :
    (outside text codes rows).Sublist rows := by
  induction rows generalizing codes with
  | nil => simp [outside]
  | cons r rs ih =>
    rw [outside]
    split
    · exact (ih _).cons _
    · cases Catalog.position codes r.slice with
      | member | terminator => exact (ih _).cons _
      | outside => exact (ih _).cons₂ _

private theorem scan (text : String) (rows : List Row) (codes : Option Catalog) (out : Array FileImport) :
    (rows.foldl (Vive.Source.Rows.visibleStep (hidden text) FileImport.append) (codes,out)).2.toList =
      out.toList ++ ((outside text codes rows).filterMap (pick text)).flatten := by
  induction rows generalizing codes out with
  | nil => simp [outside]
  | cons r rs ih =>
    rw [List.foldl_cons,Vive.Source.Rows.visibleStep,outside]
    by_cases masked : (hidden text).contains r.number
    · simp [masked,ih]
    simp only [masked,↓reduceIte]
    cases Catalog.position codes r.slice with
    | member | terminator => exact ih _ _
    | outside =>
      cases h : FileImport.batch? r <;> simp [List.filterMap_cons,pick,FileImport.append,masked,h,ih]

def active (text : String) := outside text none (all text).toList

theorem filtered (text : String) :
    (fileImports text none).toList = ((active text).filterMap (pick text)).flatten := by
  obtain ⟨_,doc⟩ := File.all_iff.mp (rfl : (all text).toList = _)
  rw [fileImports,Vive.Source.Rows.foldVisible,doc.trace.foldl_eq]
  exact scan text _ none #[]

private theorem authored (mem : r ∈ active text) : Authored text r := by
  obtain ⟨_,doc⟩ := File.all_iff.mp (rfl : (all text).toList = _)
  exact doc.authored (Text.Suffix.start _) r ((outside_sublist ..).subset mem)

/-- A list of batches, in exact row order. Concatenation preserves
    each stem position, including repeated dependencies. -/
theorem list_iff (text : String) : (fileImports text none).toList = deps ↔
    ∃ batches, Select (Batch text) (active text) batches ∧ batches.flatten = deps := by
  rw [filtered]
  have picked (groups) : (active text).filterMap (pick text) = groups ↔ Select (Batch text) (active text) groups :=
    select_iff _ _ _ (fun _ mem _ => batch_iff (authored mem))
  simp only [←picked,exists_eq_left']

theorem member_iff (text : String) : dep ∈ fileImports text none ↔
    ∃ r, (all text)[dep.line-1]? = some r ∧ r ∈ active text ∧ ∃ ds, Batch text r ds ∧ dep ∈ ds := by
  rw [←Array.mem_toList,filtered,List.mem_flatten]
  constructor
  · rintro ⟨ds,gather,mem⟩
    obtain ⟨r,active_,hit⟩ := List.mem_filterMap.mp gather
    have group := (batch_iff (authored active_)).mp hit
    obtain ⟨i,index⟩ := List.getElem?_of_mem ((outside_sublist ..).subset active_)
    obtain ⟨_,doc⟩ := File.all_iff.mp (rfl : (all text).toList = _)
    obtain ⟨num,_⟩ := doc.index index
    exact ⟨r,by simpa [group.number mem,num] using index,active_,ds,group,mem⟩
  · rintro ⟨r,_,active_,ds,group,mem⟩
    exact ⟨ds,List.mem_filterMap.mpr ⟨r,active_,(batch_iff (authored active_)).mpr group⟩,mem⟩

def Before (a b : List FileImport) := ∀ x ∈ a, ∀ y ∈ b, x.line < y.line

theorem ordered_batches (g : Select (Batch text) (active text) batches) : batches.Pairwise Before := by
  have si : (active text).filterMap (pick text) = batches :=
    (select_iff _ _ _ (fun _ mem _ => batch_iff (authored mem))).mpr g
  have full : (all text).toList.Pairwise (fun a b => a.number < b.number) := by
    obtain ⟨_,doc⟩ := File.all_iff.mp (rfl : (all text).toList = _)
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [doc.trace.index (List.getElem?_eq_getElem hi),doc.trace.index (List.getElem?_eq_getElem hj)]
    omega
  have source := List.Pairwise.sublist (outside_sublist text (all text).toList none) full
  rw [←si,List.pairwise_filterMap]
  refine source.imp_of_mem ?_
  intro r t hr ht lt ds hd es he d md e me
  have first := (batch_iff (authored hr)).mp hd
  have second := (batch_iff (authored ht)).mp he
  rwa [first.number md,second.number me]

theorem ordered (text : String) : (fileImports text none).toList.Pairwise (fun a b => a.line ≤ b.line) := by
  have picked : Select (Batch text) (active text) ((active text).filterMap (pick text)) :=
    (select_iff _ _ _ (fun _ mem _ => batch_iff (authored mem))).mp rfl
  rw [filtered,List.pairwise_flatten]
  constructor
  · intro ds mem
    obtain ⟨r,m,hit⟩ := List.mem_filterMap.mp mem
    have row := (batch_iff (authored m)).mp hit
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _
    rw [row.number (List.getElem_mem hi),row.number (List.getElem_mem hj)]
    exact Nat.le_refl _
  · exact (ordered_batches picked).imp fun lt a x b y => Nat.le_of_lt (lt a x b y)

/-- The legacy single-import path still has strictly increasing line numbers. -/
theorem ordered_singular (single : ∀ r ∈ active text, ∀ ds, ¬Grouped text r ds) :
    (fileImports text none).toList.Pairwise (fun a b => a.line < b.line) := by
  rw [filtered,List.pairwise_flatten]
  refine ⟨?_,ordered_batches ((select_iff _ _ _ (fun _ m _ => batch_iff (authored m))).mp rfl)⟩
  intro ds mem
  obtain ⟨r,m,hit⟩ := List.mem_filterMap.mp mem
  rcases (batch_iff (authored m)).mp hit with ⟨_,_,rfl⟩ | group
  · simp
  · exact (single _ m _ group).elim

def Declared (d : Declaration) := Form d.header.number d.words

theorem module_iff (m : Module) : (fileImports text (some m)).toList = deps ↔ Select Declared m.declarations.toList deps := by
  rw [fileImports, Array.toList_filterMap]
  exact select_iff _ _ _ (fun _ _ _ => form_iff _)

end ViveProofs.CoreSyntax.Import
