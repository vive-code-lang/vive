-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Value
import ViveProofs.Parser.Family.Value
import ViveProofs.Parser.Layout.StaticWord
import ViveProofs.Parser.Layout.Calls.Runs
import ViveProofs.CodeColumns.Scope.Selection
import ViveProofs.Wire.Decimal

namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame (CodeGroup)
open Frame.Logical.CodeScope (Spelling spell atPath)
open Frame.CodeColumns (readCell)
open Frame.StaticWord (named)
open Vive.Core.Result (bind_ok toOption_ok)

private def prepared (attrs : CodeGroup.Attributes) (row : Vive.Source.Line) :=
  let d := attrs.declaration
  let d := {d with body := #[d.body[0]!,row]}
  match attrs with
  | .source _ _ true => Frame.CodeColumns.qualify d id
  | _ => .ok d

/-- The selected cell has the declared unsigned width and belongs to
    the row denoted by the member's assigned ordinal. -/
def Column (codes : Frame.Codes) (group : CodeGroup) (table : String) (index n : Nat) :=
  ∃ attrs row d fields field token width j raw,
    group.attributes = some attrs ∧ attrs.declaration.body[index+1]? = some row ∧
    prepared attrs row = .ok d ∧ Frame.CodeColumns.columns d id = .ok fields ∧
    fields.zipIdx.find? (·.1.name == table) = some (⟨field,token,.unsigned width⟩,j) ∧
    d.body[1]!.words[j+1]? = some raw ∧ CodeColumns.Unsigned (attrs.scope codes) width raw n ∧ n < 2^width.bits

/-- Counts use digits. A row or a static arithmetic operand keeps
    the word width of the same validated cell. -/
theorem Column.read (col : Column codes g table i n) (checked : use ≠ Frame.CodeColumns.CellUse.operand) :
    readCell use codes g table i =
      .ok (if use matches .count then toString n else "word(" ++ toString n ++ ")") := by
  obtain ⟨attrs,row,d,fields,name,token,width,j,raw,found,hit,prep,cols,field,read,value,fit⟩ := col
  unfold readCell Frame.CodeColumns.readRow
  simp only [found,hit]
  refine (bind_result ..).mpr ⟨d,prep,(bind_result ..).mpr ⟨fields,(CodeColumns.Scope.column_index g found hit prep).trans cols,?_⟩⟩
  simp only [CodeColumns.Scope.findColumn_eq,field,read,pure_bind]
  cases use <;> try contradiction
  all_goals cases attrs <;>
    exact (bind_result ..).mpr ⟨toString n,(CodeColumns.number_iff ..).mpr ⟨n,value,fit,rfl⟩,rfl⟩

private theorem numberColumn_iff (typed : Bool) :
    readCell (if typed then .integer else .count) codes g table i = .ok text ↔
      ∃ n, Column codes g table i n ∧ text = (if typed then "word(" ++ toString n ++ ")" else toString n) := by
  constructor
  · intro h
    unfold readCell Frame.CodeColumns.readRow at h
    split at h <;> try contradiction
    rename_i attrs found
    dsimp only at h
    split at h <;> try contradiction
    rename_i row hit
    obtain ⟨d,prep,h⟩ := bind_ok h
    rw [CodeColumns.Scope.column_index g found hit prep] at h
    obtain ⟨fields,cols,h⟩ := bind_ok h
    rw [CodeColumns.Scope.findColumn_eq] at h
    split at h <;> try contradiction
    rename_i col j field
    obtain ⟨name,token,encoding⟩ := col
    cases encoding with
    | bytes => cases typed <;> contradiction
    | floating p => cases typed <;> contradiction
    | unsigned width =>
      simp only [pure_bind] at h
      split at h <;> try contradiction
      rename_i raw read
      cases typed <;> cases attrs <;>
        obtain ⟨digits,hcell,eq⟩ := bind_ok h <;>
        obtain ⟨n,value,fit,rfl⟩ := (CodeColumns.number_iff ..).mp hcell <;>
        exact ⟨n,⟨_,row,d,fields,name,token,width,j,raw,found,hit,prep,cols,field,read,value,fit⟩,(Except.ok.inj eq).symm⟩
  · rintro ⟨n,col,rfl⟩
    cases typed
    · exact col.read (use := .count) (by intro h; cases h)
    · exact col.read (use := .integer) (by intro h; cases h)

theorem column_iff : readCell .count codes g table i = .ok text ↔ ∃ n, Column codes g table i n ∧ text = toString n :=
  numberColumn_iff false

theorem wordColumn_iff : readCell .integer codes g table i = .ok text ↔
    ∃ n, Column codes g table i n ∧ text = "word(" ++ toString n ++ ")" :=
  numberColumn_iff true

def Words (codes : Frame.Codes) (path : String) (ts out : Array Token)
    (read : Frame.ColumnReader := readCell .count codes) :=
  Codes.RewriteCells (some read) codes path none [] ts.toList (.ok out.toList)

theorem words_iff {read : Frame.ColumnReader} : codes.resolveWith path ts (some read) = .ok out ↔ Words codes path ts out read := by
  unfold Words
  rw [← Codes.resolveWith_iff]
  cases codes.resolveWith path ts (some read) <;> simp [Except.map]

private theorem bound_words :
    (codes.bindReferences ts (some (readCell .count codes))).toOption = some out ↔ Words codes "" ts out := by
  rw [← words_iff, Frame.Codes.resolveWith]
  cases codes.bindReferences ts (some (readCell .count codes)) <;> simp [SyntaxResult.inFile,failAt,Except.toOption]

/-- A computed count reads complete code references, parses the whole
    resulting expression and finishes with exact integer arithmetic. -/
def Calculated (codes : Frame.Codes) (ts out : Array Token) (size : Int) :=
  Words codes "" ts out ∧ ∃ e c n,
    Phrase 1 {path := "",tokens := out.push {ts.back! with text := "<eof>"}} e c ∧
    (token c).text = "<eof>" ∧ CodeScope.Constant e n ∧ size = n

theorem calculated_iff : Frame.Dimension.integer codes ts = .ok (out,size) ↔
    Calculated codes ts out size := by
  constructor
  · intro hit
    unfold Frame.Dimension.integer at hit
    obtain ⟨ws,words,m⟩ := except_bind_ok_iff.mp hit
    split at m <;> try contradiction
    rename_i e t read
    split at m <;> try contradiction
    rename_i n eval
    cases Except.ok.inj m
    have ref : Words codes "" ts out := by
      rw [← bound_words]
      cases h : codes.bindReferences ts (some (readCell .count codes)) <;> simp_all [Except.mapError,Except.toOption]
    rw [toOption_ok,finish_iff] at read
    change Reads (expression 1 >>= fun x => expect "<eof>" >>= fun _ => pure x) _ _ _ at read
    simp [and_assoc,exists_and_left] at read
    obtain ⟨_,c,parsed,close,rfl,rfl⟩ := read
    exact ⟨ref,_,_,_,phrase_iff.mp parsed,close,CodeScope.computed_iff.mp eval,rfl⟩
  · rintro ⟨words,e,c,n,parsed,close,eval,rfl⟩
    have read : Frame.Dimension.phrase ts out = some (e,advance c) := by
      rw [toOption_ok,finish_iff]
      change Reads (expression 1 >>= fun x => expect "<eof>" >>= fun _ => pure x) _ _ _
      simp [and_assoc,exists_and_left]
      exact ⟨_,c,phrase_iff.mpr parsed,close,rfl,rfl⟩
    have ref := toOption_ok.mp (bound_words.mpr words)
    simp [Frame.Dimension.integer,ref,read,CodeScope.computed_iff.mpr eval,
      Except.mapError,Bind.bind,Except.bind,pure,Except.pure]

def ComputedSize (codes : Frame.Codes) (ts out : Array Token) (size : String) :=
  ∃ n, Calculated codes ts out n ∧ size = toString n

theorem computed_size_iff : Frame.Dimension.evaluate codes ts = .ok (out,size) ↔
    ComputedSize codes ts out size := by
  simp only [ComputedSize,←calculated_iff,Frame.Dimension.evaluate]
  cases Frame.Dimension.integer codes ts with
  | error => simp [Except.map]
  | ok v => cases v; simp [Except.map,eq_comm,and_assoc,exists_and_left]

/-- If no computed count exists, only a whole checked primitive cell
    can supply the size. The stored spelling keeps its original sites. -/
theorem readCount_iff : Frame.Dimension.readCount codes ts = .ok (out,size) ↔
    ComputedSize codes ts out size ∨
    (∀ ws s, ¬ ComputedSize codes ts ws s) ∧ ts = out ∧
      ∃ n, Family.PrimitiveNumber (String.join (ts.toList.map (·.text))) n ∧ toString n = size := by
  simp only [← computed_size_iff, ← Family.primitive_iff]
  unfold Frame.Dimension.readCount Frame.Dimension.countResult
  cases Frame.Dimension.evaluate codes ts with
  | ok pair => cases pair; simp
  | error issue =>
    simp only [reduceCtorEq,false_or]
    split <;> rename_i hit <;>
      change Frame.primitiveCell? (String.join (ts.toList.map (·.text))) = _ at hit <;> simp [hit]

theorem required_size :
    (Frame.Dimension.required codes ts).toOption = (Frame.Dimension.readCount codes ts).toOption.map Prod.snd := by
  unfold Frame.Dimension.required
  cases Frame.Dimension.readCount codes ts <;> rfl

theorem required_code_issue (bad : (Frame.Dimension.readCount codes ts).toOption = none)
    (failed : codes.bindReferences ts (some (readCell .count codes)) = .error issue) :
    Frame.Dimension.required codes ts = .error issue := by
  have ev : Frame.Dimension.evaluate codes ts = .error (some issue) := by
    simp [Frame.Dimension.evaluate,Frame.Dimension.integer,Except.map,failed,Except.mapError,Bind.bind,Except.bind]
  simp only [Frame.Dimension.required,Frame.Dimension.readCount,Frame.Dimension.countResult,ev] at bad ⊢
  split <;> simp_all [Except.map,Except.toOption]

theorem readAt_iff : Frame.Dimension.readAt path codes ts = .ok n ↔
    ∃ size, Frame.Dimension.required codes ts = .ok size ∧ n = some size := by
  unfold Frame.Dimension.readAt
  cases Frame.Dimension.required codes ts with
  | ok v => simp [SyntaxResult.inFile, Except.map, eq_comm]
  | error e => simp [SyntaxResult.inFile,failAt,Except.map]

/-- A generated count updates only its own position, even on failure. -/
theorem generated_count {ts probe : Array Token}
    (generated : Frame.Dimension.siteBound codes ts) :
    let site := fun (xs : Array Token) => (xs[0]!.sourceLine,xs[0]!.sourceColumn)
    Frame.Dimension.bound? (Frame.Dimension.bind codes known types ts) probe =
      if site ts = site probe then (Frame.Dimension.required codes ts).toOption
      else Frame.Dimension.bound? types probe := by
  intro site
  simp only [Frame.Dimension.bind,generated,↓reduceIte,pure,Bind.bind,Id.run,
    Frame.Dimension.bound?,Std.HashMap.getElem?_insert,beq_iff_eq]
  by_cases same : site ts = site probe
  · erw [if_pos same,if_pos same]; rfl
  · erw [if_neg same,if_neg same]

/-- Successful ordinary counts preserve every site. An unresolved count
    can record its issue only at its own position. -/
theorem ordinary_count {ts : Array Token}
    (ordinary : Frame.Dimension.siteBound codes ts = false) :
    let next := (Frame.Dimension.bind codes known types ts).counts
    next = types.counts ∨ ((Frame.Dimension.readCount codes ts).toOption = none ∧
      ∀ p, (next[p]?).map Thunk.get =
        if (ts[0]!.sourceLine,ts[0]!.sourceColumn) = p then
          some (Frame.Dimension.required codes ts) else (types.counts[p]?).map Thunk.get) := by
  simp only [Frame.Dimension.bind,ordinary,Bool.false_eq_true,↓reduceIte,pure,Bind.bind,Id.run]
  split
  · exact .inl rfl
  cases r : Frame.Dimension.readCount codes ts with
  | ok pair => cases pair; exact .inl rfl
  | error issue =>
    dsimp only
    split
    · exact .inl rfl
    refine .inr ⟨rfl,?_⟩
    intro p
    simp only [Std.HashMap.getElem?_insert,beq_iff_eq]
    by_cases same : (ts[0]!.sourceLine,ts[0]!.sourceColumn) = p
    · erw [if_pos same,if_pos same]; simp [Frame.Dimension.required,r,Except.map]; rfl
    · erw [if_neg same,if_neg same]

/-- Ordinary occurrences share the resolved size under both spellings. -/
theorem ordinary_spelling {ts : Array Token}
    (ordinary : Frame.Dimension.siteBound codes ts = false)
    (fresh : types.bindings.contains (Frame.Dimension.key ts) = false)
    (read : Frame.Dimension.readCount codes ts = .ok (out,size)) :
    Frame.Dimension.bind codes known types ts =
      (types.insert (Frame.Dimension.key ts) size).insert (Frame.Dimension.key out) size := by
  simp [Frame.Dimension.bind,ordinary,fresh,read]

/-- The defining file can diagnose an invalid catalog before a
    dependent count reports that its known supplier is missing. -/
theorem unavailable_catalog (ordinary : Frame.Dimension.siteBound codes ts = false)
    (failed : Frame.Dimension.readCount codes ts = .error issue)
    (named : known issue.token.text = true) (missing : codes.groupAt? issue.token = none) :
    Frame.Dimension.bind codes known types ts = types := by
  simp [Frame.Dimension.bind,ordinary,failed,named,missing]

def NamedValue (books : Frame.StaticWord.Scope) (path : String) (ts : Array Token) (site : Site) (v : Frame.StaticWord.Constant) :=
  let ts := Frame.selectOperands (Frame.Logical.SetList.delimit ts)
  if ts.any (·.text.contains ':') then
    ∃ codes ws, books.codes.get = .ok codes ∧ Words codes path ts ws (readCell .integer codes) ∧ Value books path (Frame.selectOperands ws) site v
  else Value books path ts site v

theorem named_iff : named books path ts site = .ok v ↔ NamedValue books path ts site v := by
  unfold named NamedValue
  dsimp only
  split
  · simp only [pure_bind,bind_result,words_iff,value_iff,exists_and_left]
    cases books.codes.get <;> simp [Except.mapError,atPath,failAt]
  · simp only [bind_pure,value_iff]

theorem NamedValue.fits (h : NamedValue books path ts site v) : FitsRep v.hint.rep v.number := by
  simp only [NamedValue] at h
  split at h
  · obtain ⟨_,_,_,_,read⟩ := h; exact read.fits
  · exact h.fits

end ViveProofs.Parser.Layout.Static

namespace ViveProofs.Parser.Layout.CodeScope
open Vive.Surface
open Frame.Logical.CodeScope

/-- A computed name consumes one delimited expression whose qualified references
    and exact arithmetic are the ones a fixed dimension would use. -/
theorem computed_name (hit : Formula.splice groups ts i = .ok (.join name width)) :
    ∃ stem start stop out w, Formula.head? ts i = some (stem,start) ∧
      Calls.Run ts.size (fun j => ts[j]!.text != "}") start stop ∧ ts[stop]!.text = "}" ∧
      Static.Calculated groups (ts.extract start stop) out w ∧
      0 ≤ w ∧ w < UInt64.size ∧ name = stem ++ toString w ∧ width = stop-i := by
  unfold Formula.splice at hit
  split at hit
  case h_2 => cases hit
  rename_i stem start hs
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i closed
  let accept := fun (j : Nat) => ts[j]!.text != "}"
  let stop := Frame.Logical.Calls.through ts.size accept start
  change stop < ts.size at closed
  have live : start ≤ ts.size := by
    by_cases h : start ≤ ts.size
    · exact h
    have last : ¬ start < ts.size := by omega
    unfold stop at closed
    rw [Frame.Logical.Calls.through] at closed
    simp [last] at closed
  have run : Calls.Run ts.size accept start stop := (Calls.through_iff live).mp rfl
  have end_ : ts[stop]!.text = "}" := by
    have := run.stop.resolve_left (by omega)
    simpa [accept] using this
  split at hit <;> try contradiction
  rename_i out n read
  split at hit <;> try contradiction
  rename_i fit
  cases hit
  simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
  exact ⟨stem,start,stop,out,n,hs,run,end_,Static.calculated_iff.mp read,fit.1,fit.2,rfl,rfl⟩

end ViveProofs.Parser.Layout.CodeScope
