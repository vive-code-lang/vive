-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Slots
import ViveProofs.CoreSyntax.File.Through
import ViveProofs.CoreSyntax.Headers.Codes
import ViveProofs.CoreSyntax.Headers.Prefix.Interface

/-! Header processing at one authored row. A code declaration
    claims its indented members. An interface or product
    ends at the next top-level lexical row. A logical declaration
    records its header under the current scope. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source (Declaration)
open Vive.Source.Headers (Context Scope Entry Head numericTableHead mapHead scopedFields layoutHeader?)
open Vive.Source.Rows (Row topLevel Cursor endIndented)
open Vive.Source.Bodies (logicalHead isSignatureDeclaration)
open File (CursorAt)
open Header (bind_iff)

def codeHead (r : Row) := Vive.Source.codesHead r.slice

theorem codeHead_iff (src : File.Authored text r) : codeHead r ↔
    Prefix.Phrase r.slice.toString.toList ["codes"] ∨ Prefix.Phrase r.slice.toString.toList ["pub","codes"] := by
  simp [codeHead,Vive.Source.codesHead,Prefix.row_iff src]

def boundary (text : String) (r : Row) := (File.find topLevel r.after (remaining text r.after)).1

theorem boundary_eq (h : CursorAt text r.after) : boundary text r = endIndented text r.after := by
  obtain ⟨_,tail⟩ := remaining_trace h
  simp only [boundary,endIndented,tail.seek_eq]

def NumericGroup (text : String) (ctx : Context) (r : Row) (s t : Scope) (stop : Cursor) (ds : Array Declaration) :=
  stop = boundary text r ∧ ctx.numeric s r = .ok (t,ds)

theorem numeric_header_size (h : Vive.Source.NumericTables.header r line = .ok d) : d.body.size ≤ 1 := by
  unfold Vive.Source.NumericTables.header at h
  dsimp only at h
  split at h
  · cases h; simp
  · split at h <;> cases h
    simp

/-- Without a column schema, the body is precisely the sequence of
    original lexical rows ending at a dedent or the end of the file. -/
theorem numeric_rows (r : Row) (cursor : CursorAt r.slice.str r.after) :
    Vive.Source.NumericTables.authored r {header := line} = d ↔
      ∃ stop, CodeRows r.after (remaining r.slice.str r.after) {header := line} stop d := by
  change (Vive.Source.Headers.codeBody r.slice.str r.after {header := line}).2 = d ↔ _
  simp only [← codeBody_iff cursor]
  cases Vive.Source.Headers.codeBody r.slice.str r.after {header := line}
  simp

private theorem retained (rows : MemberRows depth start lines first stop last) :
    last.header = first.header ∧ last.isColumn = first.isColumn := by
  induction rows with
  | eof | end_ => exact ⟨rfl,rfl⟩
  | next _ _ _ ih => rw [ih.1,ih.2]; unfold codeLine; split <;> exact ⟨rfl,rfl⟩

/-- The offset builder receives exactly the authored integer or byte
    rows. Its cumulative endpoints count decoded elements in row order. -/
theorem literal_workers (r : Row) (cursor : CursorAt r.slice.str r.after)
    (plain : Vive.Source.NumericTables.starts ({header := line} : Declaration).words = false)
    (read : Vive.Source.NumericTables.read r {header := line} = .ok ds) :
    ∃ stop d unit, CodeRows r.after (remaining r.slice.str r.after) {header := line} stop d ∧ d.isColumn = false ∧
      Vive.Source.Blocks.finishBlock {file := line.file} d = .ok unit ∧ unit.declarations = ds := by
  unfold Vive.Source.NumericTables.read at read
  generalize authored : Vive.Source.NumericTables.authored r {header := line} = d at read
  obtain ⟨stop,rows⟩ := (numeric_rows r cursor).mp authored
  have same : d.header = line := (retained rows).1
  have raw : Vive.Source.NumericTables.starts d.words = false := by
    rw [Declaration.words,same]
    exact plain
  simp only [raw,same,Bool.false_eq_true,↓reduceIte,bind_iff,pure,Except.pure,Except.ok.injEq] at read
  obtain ⟨unit,expanded,eq⟩ := read
  exact ⟨stop,d,unit,rows,(retained rows).2,expanded,eq⟩

/-- A table's retained declaration contains at most one schema row, and
    its names enter only the selected visibility scope. -/
theorem numeric_scope (ok : (ctx : Context).numeric s r = .ok (t,ds)) :
    ∃ d : Declaration, ds = #[d] ∧ d.body.size ≤ 1 ∧
      (if d.isPrivate then t.tables = s.tables else t.privateTables = s.privateTables) := by
  simp only [Context.numeric,bind_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ok
  obtain ⟨d,read,ts,_,rfl,rfl⟩ := ok
  refine ⟨_,rfl,numeric_header_size read,?_⟩
  split <;> rfl

def CodeGroup (text : String) (ctx : Context) (r : Row) (s t : Scope) (stop : Cursor) (ds : Array Declaration) :=
  ∃ d, CodeForm text r.after ⟨r.number,Vive.Source.catalogWords r.slice,ctx.file,1⟩ stop d ∧
    ctx.catalog s r stop {d with
      exported := Vive.Source.RowHead.begins r.slice ["pub"]
      body := Vive.Surface.Frame.CodeColumns.annotate d.body} = .ok (t,ds)

def indentedStop (text : String) (r : Row) :=
  (File.findBy Vive.Source.Rows.bodyStep r.after (Vive.Source.Rows.nesting r.slice 0) (remaining text r.after)).1

theorem indentedStop_eq (h : CursorAt text r.after) : indentedStop text r =
    Vive.Source.Rows.bodyEnd text r.after (Vive.Source.Rows.nesting r.slice 0) := by
  obtain ⟨_,tail⟩ := remaining_trace h
  simp only [indentedStop,Vive.Source.Rows.bodyEnd,tail.seekBy_eq]

def IndentedGroup (text : String) (ctx : Context) (r : Row) (s t : Scope) (stop : Cursor) (ds : Array Declaration) :=
  stop = indentedStop text r ∧ ctx.indented s (text.extract r.slice.startPos ⟨stop.byte⟩) r.number = .ok (t,ds)

private theorem group_iff (row : File.Authored text r) (at_ : CursorAt text r.after) (ctx : Context) :
    ctx.group s r = .ok (t,entry) ↔ ∃ stop ds, IndentedGroup text ctx r s t stop ds ∧ entry = .group stop ds := by
  unfold Context.group
  simp only [row.source,IndentedGroup,indentedStop_eq at_,bind_iff,Prod.exists,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,ds,decl,rfl,rfl⟩; exact ⟨_,ds,⟨rfl,decl⟩,rfl⟩
  · rintro ⟨_,ds,⟨rfl,decl⟩,rfl⟩; exact ⟨_,ds,decl,rfl,rfl⟩

private theorem named (fn : (Head.read slice).fn) : logicalHead slice := by
  have ok : Vive.Source.callableHead slice "fn" := by
    unfold Head.fn Head.read at fn
    unfold Vive.Source.callableHead
    cases pub : Vive.Source.RowHead.after? slice "pub" with
    | none => simpa [pub] using fn
    | some bare =>
      cases policy : Vive.Source.RowHead.after? bare "policy" <;> simp_all
  simp [logicalHead,Vive.Source.Bodies.functionHead,ok]

def DeclarationPlan (text : String) (ctx : Context) (r : Row) (s t : Scope) (entry : Entry) : Prop :=
  if mapHead r.slice then ∃ ds, ctx.mapping s r = .ok (t,ds) ∧ entry = .group r.after ds
  else if numericTableHead r.slice then ∃ stop ds, NumericGroup text ctx r s t stop ds ∧ entry = .group stop ds
  else if codeHead r then ∃ stop ds, CodeGroup text ctx r s t stop ds ∧ entry = .group stop ds
  else if Vive.Source.Headers.indentedHead r.slice then
    ∃ stop ds, IndentedGroup text ctx r s t stop ds ∧ entry = .group stop ds
  else if isSignatureDeclaration r.slice then
    ∃ n, File.Authored text r ∧ ctx.signature s r = .ok (t,n) ∧ entry = .group (r.through n).after #[]
  else if logicalHead r.slice then Logical ctx r s t entry
  else ctx.ordinary s r = .ok t ∧ entry = .skip

def Plan (text : String) (ctx : Context) (r : Row) (s t : Scope) (entry : Entry) : Prop :=
  if s.physicalBody then
    let next := s.annotateSlots (Vive.Source.Headers.annotatedOperands r.slice)
    t = {next with physicalBody := Vive.Source.procedureRow true r.slice} ∧ entry = .skip
  else if !topLevel r.slice then t = s ∧ entry = .skip
  else if let some rest := Vive.Source.RowHead.after? r.slice "implements" then t = s.implement r rest ∧ entry = .skip
  else if let some ws := layoutHeader? (Head.read r.slice).bare then
    if scopedFields ws then ∃ stop ds, IndentedGroup text ctx r s t stop ds ∧ entry = .group stop ds
    else
      let d := {header := ⟨r.number,.text ws,ctx.file,1⟩,exported := r.slice.startPos != (Head.read r.slice).bare.startPos}
      let (_,d) := Vive.Source.Headers.codeBody r.slice.str r.after d
      ∃ fs, Vive.Frontend.Layouts.schema (ctx.file.getD "") s.frames d = .ok fs ∧
        t = {s with frames := fs} ∧ entry = .skip
  else if (Head.read r.slice).fn then Logical ctx r s t entry
  else if (Head.read r.slice).slots then Slots text ctx r s t entry
  else DeclarationPlan text ctx r s t entry

theorem plan_iff (row : File.Authored text r) (at_ : CursorAt text r.after) (ctx : Context) :
    ctx.plan s r = .ok (t,e) ↔ Plan text ctx r s t e := by
  unfold Context.plan Plan
  dsimp only
  split
  · simp [eq_comm]
  split
  · simp [eq_comm]
  cases Vive.Source.RowHead.after? r.slice "implements"
  case some rest => simp [eq_comm]
  dsimp only
  cases found : layoutHeader? (Head.read r.slice).bare
  case some ws =>
    dsimp only
    split
    · exact group_iff row at_ ctx
    · simp only [bind_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨fs,decl,rfl,rfl⟩; exact ⟨fs,decl,rfl,rfl⟩
      · rintro ⟨fs,decl,rfl,rfl⟩; exact ⟨fs,decl,rfl,rfl⟩
  dsimp only
  split
  · exact logical_iff ..
  split
  · exact slots_iff row ctx
  unfold Context.declaration DeclarationPlan
  dsimp only
  have map : Vive.Source.RowHead.begins (Head.read r.slice).bare ["map"] = mapHead r.slice := rfl
  have table : (Vive.Source.RowHead.after? (Head.read r.slice).bare "table").isSome = numericTableHead r.slice := rfl
  simp only [map,table,codeHead]
  split
  · simp only [bind_iff,Prod.exists,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨_,ds,decl,rfl,rfl⟩; exact ⟨ds,decl,rfl⟩
    · rintro ⟨ds,decl,rfl⟩; exact ⟨_,ds,decl,rfl,rfl⟩
  split
  · simp only [row.source,NumericGroup,boundary_eq at_,bind_iff,Prod.exists,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨_,ds,decl,rfl,rfl⟩; exact ⟨_,ds,⟨rfl,decl⟩,rfl⟩
    · rintro ⟨_,ds,⟨rfl,decl⟩,rfl⟩; exact ⟨_,ds,decl,rfl,rfl⟩
  split
  · simp only [row.source,CodeGroup,← codeDeclaration_iff at_]
    cases Vive.Source.Headers.codeDeclaration text r.after ⟨r.number,Vive.Source.catalogWords r.slice,ctx.file,1⟩
    simp only [bind_iff,Prod.exists,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨_,ds,decl,rfl,rfl⟩; exact ⟨_,ds,⟨_,⟨rfl,rfl⟩,decl⟩,rfl⟩
    · rintro ⟨_,ds,⟨_,⟨rfl,rfl⟩,decl⟩,rfl⟩; exact ⟨_,ds,decl,rfl,rfl⟩
  split
  · exact group_iff row at_ ctx
  split
  · simp only [bind_iff,Prod.exists,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨_,n,decl,rfl,rfl⟩; exact ⟨n,row,decl,rfl⟩
    · rintro ⟨n,_,decl,rfl⟩; exact ⟨_,n,decl,rfl,rfl⟩
  split
  · exact logical_iff ..
  · simp only [bind_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    simp [←and_assoc,exists_and_right,eq_comm]

private theorem grouped {slice : Substring} {ws : List String}
    (found : layoutHeader? (Head.read slice).bare = some ws) (typed : scopedFields ws = true) :
    Vive.Source.Headers.indentedHead slice = true := by
  have same : (Head.read slice).bare = Vive.Source.RowHead.bare slice := by simp only [Head.read,Vive.Source.RowHead.bare]
  rw [same] at found
  unfold Vive.Source.Headers.indentedHead
  rw [found]
  exact typed

theorem Plan.group (h : Plan text ctx r s t (.group stop ds)) :
    topLevel r.slice ∧ ((mapHead r.slice ∧ stop = r.after ∧ ctx.mapping s r = .ok (t,ds)) ∨
      (numericTableHead r.slice ∧ NumericGroup text ctx r s t stop ds) ∨
      (codeHead r ∧ CodeGroup text ctx r s t stop ds) ∨
      (Vive.Source.Headers.indentedHead r.slice ∧ IndentedGroup text ctx r s t stop ds) ∨
      (isSignatureDeclaration r.slice ∧ File.Authored text r ∧ ∃ n, ctx.signature s r = .ok (t,n) ∧
        stop = (r.through n).after ∧ ds = #[])) := by
  unfold Plan at h
  split at h
  · cases h.2
  split at h
  · cases h.2
  refine ⟨by simpa using ‹¬(!topLevel r.slice) = true›,?_⟩
  split at h
  · cases h.2
  split at h
  · rename_i ws found
    split at h
    · rename_i typed
      obtain ⟨_,_,g,e⟩ := h; cases e
      exact .inr (.inr (.inr (.inl ⟨grouped found typed,g⟩)))
    · obtain ⟨_,_,_,e⟩ := h; cases e
  split at h
  · exact h.no_group.elim
  split at h
  · rcases h.entries with ⟨_,head⟩|same|⟨_,same⟩
    · exact head.no_group.elim
    · cases same
    · cases same
  unfold DeclarationPlan at h
  split at h
  · obtain ⟨_,g,e⟩ := h; cases e; exact .inl ⟨by assumption,rfl,g⟩
  right
  split at h
  · obtain ⟨_,_,g,e⟩ := h; cases e; exact .inl ⟨by assumption,g⟩
  split at h
  · obtain ⟨_,_,g,e⟩ := h; cases e; exact .inr (.inl ⟨by assumption,g⟩)
  split at h
  · obtain ⟨_,_,g,e⟩ := h; cases e; exact .inr (.inr (.inl ⟨by assumption,g⟩))
  split at h
  · obtain ⟨n,row,g,e⟩ := h; cases e; exact .inr (.inr (.inr ⟨by assumption,row,n,g,rfl,rfl⟩))
  split at h
  · exact h.no_group.elim
  · cases h.2

theorem Plan.resume (h : Plan text ctx r s t (.group stop ds)) (cur : CursorAt text r.after) : CursorAt text stop := by
  rcases h.group.2 with ⟨_,rfl,_⟩ | ⟨_,eq,_⟩ | ⟨_,d,rows,_⟩ | ⟨_,eq,_⟩ | ⟨_,auth,n,_,rfl,_⟩
  · exact cur
  · rw [eq,boundary_eq cur]; exact cur.seekBy _ _
  · exact rows.resume cur
  · rw [eq,indentedStop_eq cur]; exact cur.seekBy _ _
  · exact cur.through auth _

theorem Plan.logical (h : Plan text ctx r s t (.logical head)) :
    topLevel r.slice ∧ logicalHead r.slice ∧ Logical ctx r s t (.logical head) := by
  unfold Plan at h
  split at h
  · cases h.2
  split at h
  · cases h.2
  refine ⟨by simpa using ‹¬(!topLevel r.slice) = true›,?_⟩
  split at h
  · cases h.2
  split at h
  · split at h <;> obtain ⟨_,_,_,e⟩ := h <;> cases e
  split at h
  · rename_i fn
    exact ⟨named fn,h⟩
  split at h
  · rcases h.entries with mark|same|⟨_,same⟩
    · exact mark
    · cases same
    · cases same
  unfold DeclarationPlan at h
  split at h
  · obtain ⟨_,_,e⟩ := h; cases e
  split at h
  · obtain ⟨_,_,_,e⟩ := h; cases e
  split at h
  · obtain ⟨_,_,_,e⟩ := h; cases e
  split at h
  · obtain ⟨_,_,_,e⟩ := h; cases e
  split at h
  · obtain ⟨_,_,_,e⟩ := h; cases e
  split at h
  · rename_i mark
    exact ⟨mark,h⟩
  · cases h.2

end ViveProofs.CoreSyntax.Headers
