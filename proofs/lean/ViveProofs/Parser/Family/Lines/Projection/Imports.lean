-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.SourceRows
import ViveProofs.Imports.Direct

/-! Every expansion retains the text it came from, its template scope and
    the exact imported rows available when its component was visited. -/
namespace ViveProofs.Parser.Family.Lines.Projection
open Vive.Source (Files FileNames ExpandedSource ExpandedFiles readCatalog expandFrame)
open Vive.Surface.Frame renaming Codes → Library
open Vive.Surface.Frame (TemplateScope)
open Vive.Core.Result (forIn_inv bind_ok)
open Std

private theorem overlay (old : Books base) (more : Books added) : Books (base.includeDirect added) := by
  refine ⟨?_,old.2⟩
  intro k g hit
  rw [Library.group?,Imports.overlay] at hit
  cases first : added.direct[k]? with
  | some row =>
    simp [first] at hit
    subst row
    exact more.1 k g (by simp [Library.group?,first])
  | none =>
    apply old.1 k g
    simpa [first,Library.group?,Library.includeDirect] using hit

private theorem literal : Books (readCatalog f rows ns e scope) := by
  unfold readCatalog
  split
  · exact init
  · exact overlay codeHeaders_books codeHeaders_books

theorem Books.project {index : Thunk Library} (ok : Books index.get) :
    Books (FileNames.catalog names index only) := by
  refine ⟨?_,ok.1⟩
  intro k g hit
  obtain ⟨_,id,_,row⟩ := (Imports.visible_iff names index only).mp hit
  exact ok.1 id g row

private theorem listed {m : HashMap String α} {xs : List (String × α)}
    (hit : (m.insertMany xs)[k]? = some v) : (k,v) ∈ xs ∨ m[k]? = some v := by
  induction xs generalizing m with
  | nil => exact .inr (by simpa using hit)
  | cons p tail ih =>
    obtain ⟨n,w⟩ := p
    rw [HashMap.insertMany_cons] at hit
    rcases ih hit with mem | first
    · exact .inl (List.mem_cons_of_mem _ mem)
    rw [HashMap.getElem?_insert] at first
    split at first
    · simp_all
    · exact .inr first

structure SourceRead (files : Files) (templates : String → TemplateScope) (x : ExpandedSource) : Prop where
  present : (x.file,x.source) ∈ files.texts
  selected : ∃ (bound : Files) (index : Thunk Library), Books index.get ∧ x.codes = bound.headerCatalog index x.file
  expansion : x.expansion.get = expandFrame (some x.file) x.source (templates x.file) x.codes

theorem SourceRead.books (read : SourceRead files templates x) : Books x.codes := by
  obtain ⟨bound,idx,h,eq⟩ := read.selected
  rw [eq]
  exact h.project (names := bound.names.getD x.file {}) (only := true)

private def Prepared (files : Files) (templates : String → TemplateScope) (rows : HashMap String ExpandedSource) :=
  ∀ (key : String) x, rows[key]? = some x → SourceRead files templates x

private theorem Prepared.add (known : Prepared files templates rows) (hit : SourceRead files templates input) :
    Prepared files templates (rows.insert key input) := by
  intro k x read
  rw [HashMap.getElem?_insert] at read
  split at read
  · cases read; exact hit
  · exact known k x read

private theorem finish {rows : HashMap String ExpandedSource} (known : Prepared files templates rows)
    (library : Books (idx : Thunk Library).get) (bound : Files) (generated : List (String × Vive.Surface.Frame.Expansion × Vive.Source.Issued)) :
    ∀ input ∈ files.texts.map (fun (file,src) =>
      match rows[file]? with
      | some saved => saved
      | none =>
        let codes := bound.headerCatalog (bound.expansionIndex idx generated file) file
        ⟨file,src,codes,Thunk.mk fun _ => expandFrame (some file) src (templates file) codes⟩),
      SourceRead files templates input := by
  intro x mem
  obtain ⟨⟨f,src⟩,at_,rfl⟩ := List.mem_map.mp mem
  dsimp only
  split
  · exact known _ _ (by assumption)
  · exact ⟨at_,⟨bound,bound.expansionIndex idx generated f,library,rfl⟩,rfl⟩

private theorem generatedBooks (bound : Files) (issued : HashMap String Vive.Source.Issued)
    (changes : Array (String × Vive.Surface.Frame.Expansion × Vive.Source.LocalNames.Inventory)) (known : Books codes) :
    Books (changes.foldl (init := codes) fun acc (file,e,declared) =>
      let scope := bound.headerCatalog (.pure codes) file
      let data := readCatalog file declared.catalog (bound.names.getD file {}) e {scope with issued := .pure (issued.getD file {})}
      {acc with direct := acc.direct.insertMany data.direct, staticTables := acc.staticTables.insertMany data.staticTables}) := by
  rw [←Array.foldl_toList]
  apply List.foldlRecOn (motive := Books)
  · exact known
  · rintro acc got ⟨owner,image,declared⟩ _
    exact overlay got literal

attribute [local irreducible] Files.bindGroup Files.bindData

/-- Each imported alias denotes a selected group of single-line member words.
    Cyclic peers share the previous component's index. -/
theorem declarationCodes (ok : Files.expandHeaders files templates external symbol = .ok out)
    (start : Books external) :
    Books out.catalog.get ∧ ∀ x ∈ out.sources, SourceRead files templates x := by
  let initial := Thunk.mk fun _ => files.inventories.foldl (init := external) fun acc (file,data) =>
    acc.includeDirect (readCatalog file data.catalog (files.names.getD file {}))
  have literals : Books initial.get := by
    dsimp only [initial,Thunk.get,Thunk.mk]
    rw [←Array.foldl_toList]
    apply List.foldlRecOn (motive := Books)
    · exact start
    · intro acc kept item _
      exact overlay kept literal
  have none_ : Prepared files templates {} := by simp [Prepared]
  unfold Files.expandHeaders at ok
  dsimp only at ok
  split at ok
  · cases Except.ok.inj ok
    exact ⟨literals,finish none_ literals _ _⟩
  obtain ⟨⟨fs,_,cat,_,rows,_⟩,run,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  have checked : Books cat.get ∧ Prepared files templates rows := by
    refine forIn_inv run (fun x => Books x.2.2.1.get ∧ Prepared files templates x.2.2.2.2.1) ⟨literals,none_⟩ ?_
    rintro group _ ⟨prev,gen,idx,issued,known,refresh⟩ next ⟨books,inputs⟩ step
    dsimp only at step
    split at step
    all_goals
      simp only [pure_bind] at step
      obtain ⟨⟨changes,saved⟩,scan,step⟩ := bind_ok step
      have kept : Prepared files templates saved := by
        refine forIn_inv scan (fun x => Prepared files templates x.2) inputs ?_
        rintro file _ ⟨updates,pre⟩ after_ inv read
        dsimp only at read
        split at read
        · rename_i src found
          have listed_ := (listed (m := {}) found).resolve_right (by simp)
          have present := (List.mem_filter.mp listed_).1
          split at read <;> cases Except.ok.inj read <;>
            refine inv.add ⟨present,⟨_,_,?_,rfl⟩,rfl⟩ <;> exact books
        · cases Except.ok.inj read; exact inv
      simp only [pure_bind] at step
      split at step
      · cases Except.ok.inj step; exact ⟨books,kept⟩
      obtain ⟨⟨_,_⟩,_,step⟩ := bind_ok step
      dsimp only at step
      split at step <;> try split at step
      all_goals
        first | cases Except.ok.inj step | obtain ⟨bound,_,step⟩ := bind_ok step; cases Except.ok.inj step
        exact ⟨generatedBooks _ _ changes books,kept⟩
  exact ⟨checked.1,finish checked.2 checked.1 _ _⟩

end ViveProofs.Parser.Family.Lines.Projection
