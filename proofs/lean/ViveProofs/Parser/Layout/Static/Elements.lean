-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Endpoint
import ViveProofs.Parser.Layout.Static.Trace
import ViveProofs.Parser.Layout.Static.Diagnostic

/-! A selected element is one substituted expression per source row.
    The usual expression reader interprets each resulting operand. -/
namespace ViveProofs.Parser.Layout.Static.Elements
open Vive.Surface
open Frame.Logical.Static.Elements (pending)

def walk := Frame.Logical.Static.Elements.walkWith

theorem selection (ok : Frame.Logical.Static.Elements.read codes path ts i close = .ok (f,first,last)) :
    let view := Frame.Logical.selectorView ts i
    ∃ c, Family.Header (some codes) {path,tokens:=view.tokens,pos:=view.start} f c ∧
      ts[c.pos+view.offset]!.text = "=>" ∧ first = c.pos+view.offset+1 ∧ first < last ∧
      Frame.elementEnd? ts first [close] = some last := by
  unfold Frame.Logical.Static.Elements.read at ok
  obtain ⟨⟨rows,c⟩,hr,ho⟩ := (bind_result ..).mp ok
  dsimp only at ho
  split at ho <;> try contradiction
  rename_i arrow
  split at ho <;> try contradiction
  rename_i stop he
  split at ho <;> try contradiction
  rename_i nonempty
  cases ho
  refine ⟨c,Family.header_iff.mp (finish_iff.mp hr),?_,rfl,nonempty,he⟩
  exact beq_iff_eq.mp arrow

def item (opening : Token) (out body : List Token) : List Token :=
  if opening.isDelimiter && Vive.Surface.Column.simple body.toArray then out ++ body else
  out ++ (if out.isEmpty || opening.isDelimiter then [] else [opening.toSite.token ","]) ++ [opening] ++ body ++ [opening.toSite.token ")"]

private theorem bounds (ok : Frame.Logical.Static.Elements.read codes path ts i close = .ok (f,first,last)) :
    i < first ∧ first < last ∧ last < ts.size := by
  obtain ⟨c,h,_,rfl,start,stop⟩ := selection ok
  obtain ⟨_,_,token,_⟩ := Family.element_closes stop
  have initial := view_progress ts i
  have before : (Frame.Logical.selectorView ts i).start+5 ≤ c.pos := h.span.2
  exact ⟨by omega,start,(Array.getElem?_eq_some_iff.mp token).choose⟩

def operand (outer : Outer) (ts : Array Token) (i first stop : Nat) (f : Frame.Family)
    (scope : Frame.Family.Scope) (column : Bool) : Pattern :=
  let site := ts[i]!.toSite
  let opening := if column then site.delimiter "(" else site.token "("
  ⟨ts.extract first stop,ts.back!,opening,0,f,false,scope,first,outer.map (·.inside i)⟩

def expand (codes : Frame.Family.Scope) (path : String) (p : Pattern) (row : Array String × Nat) (bound : Array Token) :=
  if pending bound then walk (some (p.bind row).2) codes path (bound.push p.marker) 0 #[] else .ok bound

def add (codes : Frame.Family.Scope) (path : String) (p : Pattern) (out : Array Token) (row : Array String × Nat) := do
  let (bound,ctx) := p.bind row
  let cells ← if pending bound then walk (some ctx) codes path (bound.push p.marker) 0 #[] else .ok bound
  return Frame.Logical.Static.Elements.append p.anchor out cells

private theorem add_eq (codes path p out row) : add codes path p out row = (do
    let cells ← expand codes path p row (p.bind row).1
    return Frame.Logical.Static.Elements.append p.anchor out cells) := by
  unfold add expand
  dsimp only
  split <;> rfl

def emit (codes : Frame.Family.Scope) (path : String) (p : Pattern) :=
  p.selection.rows.toList.zipIdx.foldlM (add codes path p) #[]

/-- Each operand binds in the selected scope before reading its nested
    selectors. Siblings consume successive rows in source order. -/
inductive Items (codes : Frame.Family.Scope) (path : String) (p : Pattern) :
    List (Array String × Nat) → List Token → List Token → Prop
  | done : Items codes path p [] out out
  | more (bind : p.Binds row bound) (nested : expand codes path p row bound = .ok cells)
      (tail : Items codes path p rows (item p.anchor out cells.toList) result) :
      Items codes path p (row :: rows) out result
private theorem append (site out cells) :
    (Frame.Logical.Static.Elements.append site out cells).toList = item site out.toList cells.toList := by
  unfold Frame.Logical.Static.Elements.append item
  simp only [Array.toArray_toList]
  split
  · simp
  cases out <;> simp [Array.isEmpty,List.isEmpty_iff] <;> split <;> simp_all [List.append_assoc]

private theorem ordered {rows : List (Array String × Nat)} (ok : rows.foldlM (add codes path p) acc = .ok out) :
    Items codes path p rows acc.toList out.toList := by
  induction rows generalizing acc with
  | nil => cases Except.ok.inj ok; exact .done
  | cons row more ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,one,tail⟩ := (bind_result ..).mp ok
    rw [add_eq] at one
    obtain ⟨cells,nested,inserted⟩ := (bind_result ..).mp one
    cases Except.ok.inj inserted
    refine .more (p.bind_iff.mp rfl) nested ?_
    rw [←append]
    exact ih tail

theorem emission (ok : emit codes path p = .ok out) :
    Items codes path p p.selection.rows.toList.zipIdx [] out.toList := ordered ok

private def bracket (column : Bool) (t : Token) := if column then t.toSite.delimiter "[" else t

private theorem step (outer codes path ts i acc) :
    walk outer codes path ts i acc = if h : i+1 < ts.size then
      match Frame.elementClose? ts (i+1) with
      | none => walk outer codes path ts (i+1) (acc.push ts[i])
      | some close => do
        let (f,first,stop) ← Frame.Logical.Static.Elements.read codes path ts (i+1) close
        let column := close == "]" && Column.selected ts i
        if column && f.rows.size < 2 then
          failAt path ts[i+1].toSite "S_SYNTAX" "expected at least two selected column operands"
        let cells ← emit codes path (operand outer ts (i+1) first stop f codes column)
        walk outer codes path ts (max (i+1) stop) (acc.push (bracket column ts[i]) ++ cells)
    else .ok acc := by
  unfold walk
  rw [Vive.Surface.Frame.Logical.Static.Elements.walkWith.eq_1]
  split
  · rename_i h
    simp (config := {zeta := false}) only [operand,getElem!_pos ts (i+1) h,Frame.RowBinding.foldM,one_row]
    rfl
  · rfl

private theorem row_eq (outer first removed codes path ts) :
    rowTokens outer first removed codes path ts =
      if pending ts then
        walk (outer.map (Frame.Logical.Static.Elements.window first ts.size removed)) codes path
          (ts.push (ts.back!.toSite.token "<eof>")) 0 #[] else .ok ts := by
  rfl

private theorem smaller (read : Frame.Logical.Static.Elements.read codes path ts i close = .ok (f,first,stop))
    (bind : (operand outer ts i first stop f sources column).Binds row bound) :
    (bound.push ts.back!).size < ts.size := by
  have size := Template.Substituted.bound bind
  rw [Pattern.length] at size
  change bound.size ≤ (ts.extract first stop).size at size
  obtain ⟨_,_,_⟩ := bounds read
  rw [Array.size_extract] at size
  rw [Array.size_push]
  omega

theorem Items.sites (h : Items codes path p rows acc out) (prior : Traced p.origins acc)
    (each : ∀ row bound cells, p.Binds row bound → expand codes path p row bound = .ok cells →
      Traced p.origins cells.toList) : Traced p.origins out := by
  have mark (text : String) : Traced p.origins [p.anchor.toSite.token text] :=
    Traced.cons ⟨_,.head _,rfl,rfl,Nat.le_refl _,.inr rfl⟩ (by simp [Traced])
  have opening : Traced p.origins [p.anchor] := Traced.cons ⟨_,.head _,.refl⟩ (by simp [Traced])
  induction h with
  | done => exact prior
  | more bind nested _ ih =>
    have kept := each _ _ _ bind nested
    apply ih
    unfold item
    split
    · exact prior.append kept
    split
    · exact (((prior.append (by simp [Traced])).append opening).append kept).append (mark ")")
    · exact (((prior.append (mark ",")).append opening).append kept).append (mark ")")

private theorem origins (src : Sourced roots outer ts) (start : i < first) (inside : first < stop) (end_ : stop < ts.size) :
    Traced roots (operand outer ts i first stop f sources column).origins := by
  obtain ⟨t,hit,l⟩ := src.written _ (earlier (i:=i) (by omega))
  refine Traced.cons ⟨t,hit,l.trans ?_⟩ (src.part (fun _ => end_))
  cases column <;> exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩

private theorem copied (src : Sourced roots outer ts) (i : Nat) (acc : Array Token)
    (prior : Traced roots acc.toList) (ok : walk outer codes path ts i acc = .ok result) :
    Traced roots result.toList := by
  rw [step] at ok
  split at ok
  · rename_i live
    have keep : Origin roots ts[i] := by
      simpa only [getElem!_pos ts i (by omega)] using src.written _ (earlier live)
    split at ok
    · exact copied src (i+1) _ (by simpa using prior.append (Traced.cons keep (by simp [Traced]))) ok
    · rename_i close _
      obtain ⟨⟨f,first,stop⟩,read,eq⟩ := (bind_result ..).mp ok
      dsimp only at eq
      split at eq <;> try contradiction
      simp only [pure_bind] at eq
      obtain ⟨cells,emitted,tail⟩ := (bind_result ..).mp eq
      let column := close == "]" && Column.selected ts i
      let p := operand outer ts (i+1) first stop f codes column
      have all : Traced p.origins cells.toList := by
        apply (emission emitted).sites (by simp [Traced])
        intro row bound more bind nested
        unfold expand at nested
        split at nested
        · have small : (bound.push p.marker).size < ts.size := smaller read bind
          exact copied (prepared bind) 0 #[] (by simp [Traced]) nested
        · cases nested; exact bind.traced
      obtain ⟨start,inside,end_⟩ := bounds read
      have mark : Origin roots (bracket column ts[i]) := by
        obtain ⟨t,hit,l⟩ := keep
        refine ⟨t,hit,l.trans ?_⟩
        unfold bracket
        split
        · exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
        · exact .refl
      apply copied src (max (i+1) stop) _ _ tail
      rw [Array.toList_append,Array.push_toList]
      exact (prior.append (Traced.cons mark (by simp [Traced]))).append ((origins src start inside end_).trans all)
  · cases ok
    exact prior
termination_by (ts.size,ts.size-i)
decreasing_by all_goals first | exact Prod.Lex.left _ _ small | (apply Prod.Lex.right; omega)

theorem sites (live : i+1 < ts.size) (src : Sourced roots outer ts)
    (prior : Traced roots (copiedRow ts i levels).toList)
    (ok : rowTokens outer i (removed ts i levels) codes path (copiedRow ts i levels) = .ok out) :
    Traced roots out.toList := by
  rw [row_eq] at ok
  split at ok
  · apply copied _ 0 #[] (by simp [Traced]) ok
    refine ⟨by simpa using prior,?_⟩
    intro selected eq
    obtain ⟨c,hit,rfl⟩ := Option.map_eq_some'.mp eq
    obtain ⟨size,sourced⟩ := src.template c hit
    have end_ : rowEnd ts i < ts.size := (complete (ts:=ts) (i:=i) (by omega)).bound
    have total : i + (copiedRow ts i levels).size ≤ c.template.size := by
      simp only [copiedRow,Frame.Logical.Static.written,dedent_size,Array.size_extract]
      omega
    unfold Frame.Logical.Static.Elements.window
    dsimp only
    constructor
    · simp only [Array.size_push,dedent_size,Array.size_extract]
      omega
    · apply sourced.trans
      refine Traced.trans ?_ (dedent_sites _ _)
      intro t mem
      obtain ⟨j,inside,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
      rw [Array.getElem_extract] at eq
      rw [←eq]
      exact ⟨_,Array.mem_toList_iff.mpr (Array.getElem_mem _),.refl⟩
  · cases ok; exact prior

private theorem read (term : EndMarker ts) :
    Result path (Frame.Logical.Static.Elements.read codes path ts i close) := by
  let view := Frame.Logical.selectorView ts i
  let s : Cursor := {path,tokens:=view.tokens,pos:=view.start}
  unfold Frame.Logical.Static.Elements.read
  apply Total.Result.bind (Total.Result.finish (Family.ends (some codes) false (base:=s) (selector_marker term i)).start)
  rintro ⟨_,_⟩ _
  dsimp only
  repeat' first | split | apply Total.Result.syntaxError | trivial

private theorem checked (term : EndMarker ts) (i : Nat) (acc : Array Token) :
    Result path (walk outer codes path ts i acc) := by
  rw [step]
  split
  · split
    · exact checked term (i+1) _
    · rename_i close _
      apply (read term).bind
      rintro ⟨f,first,stop⟩ parsed
      dsimp only
      split
      · apply Total.Result.syntaxError
      · let p := operand outer ts (i+1) first stop f codes (close == "]" && Column.selected ts i)
        have each (out row) : Result path (add codes path p out row) := by
          have bind : p.Binds row (p.bind row).1 := p.bind_iff.mp rfl
          have small : ((p.bind row).1.push p.marker).size < ts.size := smaller parsed bind
          have marker : EndMarker ((p.bind row).1.push p.marker) := by simp [EndMarker,p,operand,term.back]
          unfold add
          dsimp only
          split
          · exact (checked marker 0 #[]).bind (by intros; trivial)
          · trivial
        exact (checked_rows _ each f.rows.toList.zipIdx #[]).bind fun _ _ => checked term (max (i+1) stop) _
  · trivial
termination_by (ts.size,ts.size-i)
decreasing_by all_goals first | exact Prod.Lex.left _ _ small | (apply Prod.Lex.right; omega)

theorem outcomes (outer first removed codes path ts) :
    Result path (rowTokens outer first removed codes path ts) := by
  rw [row_eq]
  split
  · exact checked (by simp [EndMarker,Site.token]) 0 #[]
  · trivial

end ViveProofs.Parser.Layout.Static.Elements
