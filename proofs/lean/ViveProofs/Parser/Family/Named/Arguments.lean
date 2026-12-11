-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Template.Reader
import Vive.Surface.Frame.Family.Arguments
import ViveProofs.Parser.Family.Row

/-! A template takes a scalar cell or an ordered table of scalar and
    tuple rows. Delimiters preserve the row boundaries in the binding. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.DeclarationFamily (grouped argument)

def Grouped (l r : String) (item : Reading String) (s : Cursor) (v : String) (t : Cursor) (bare := false) : Prop :=
  if (token s).text = l then
    if l = "[" ∧ (token (advance s)).text = r then
      l ++ r = v ∧ advance (advance s) = t
    else ∃ xs u, Series item (Probe true ",") (advance s) xs u ∧
      (token u).text = r ∧ l ++ String.intercalate "," xs ++ r = v ∧ advance u = t
  else Value s v t bare

theorem grouped_iff (read : ∀ {s w t}, Reads parser s w t ↔ item s w t) :
    Reads (grouped l r parser bare) s v t ↔ Grouped l r item s v t bare := by
  unfold grouped Grouped
  by_cases left : (token s).text = l
  · by_cases empty : l = "[" ∧ (token (advance s)).text = r
    · simp [left,empty.1,empty.2,and_assoc,exists_and_left]; exact and_comm
    · have comma : ∀ {s w t}, Reads (accept ",") s w t ↔ Probe true "," s w t := by
        intro s w t; exact probe_iff (enabled:=true)
      simp [left,empty,series_as read comma,and_assoc,exists_and_left]
      constructor
      · rintro ⟨xs,u,hs,close,after_,eq⟩
        exact ⟨xs.toList,u,hs,close,eq,after_⟩
      · rintro ⟨xs,u,hs,close,eq,after_⟩
        exact ⟨xs.toArray,u,hs,close,after_,eq⟩
  · simp [left,value_iff]

theorem Grouped.span (h : Grouped l r item s v t bare)
    (moves : ∀ {s w t}, item s w t → Span s t ∧ s.pos < t.pos) :
    Span s t ∧ s.pos < t.pos := by
  unfold Grouped at h
  split at h
  · split at h
    · rw [←h.2]; exact ⟨Span.advance.trans .advance,by simp [advance]; omega⟩
    · obtain ⟨_,u,xs,_,_,rfl⟩ := h
      have tail := (xs.span moves (fun h => h.span)).1.trans .advance
      exact ⟨Span.advance.trans tail,tail.2⟩
  · exact h.span

open Frame.DeclarationFamily (composed? namePart? namePiece)
open Layout.Template

inductive NamePart (ts : Array Token) (i : Nat) : Nat → String → Prop
  | plain (live : i < ts.size) (word : Vive.Identifier.valid ts[i]!.text) : NamePart ts i (i+1) ts[i]!.text
  | joined (start : Starts ts i) (span : Joined ts i j) (pieces : ts.all namePiece i j) :
      NamePart ts i j (Layout.Template.spelling ts i j)

theorem NamePart.bounds (h : NamePart ts i j w) : i < j ∧ j ≤ ts.size := by
  cases h with
  | plain live _ => exact ⟨by omega,live⟩
  | joined _ span _ => exact span.bounds

private theorem namePart (h : namePart? ts i = some (j,w)) : NamePart ts i j w := by
  unfold namePart? at h
  by_cases live : i < ts.size
  · obtain ⟨k,tok,e⟩ := Layout.Template.Entry.exists_ ts live
    rw [if_pos live,e.read] at h
    cases e with
    | plain =>
      simp at h
      obtain ⟨id,rfl,rfl⟩ := h
      exact .plain live id
    | name start span =>
      obtain ⟨_,_,_,_⟩ := span.hole start
      simp [show k ≠ i+1 by omega] at h
      obtain ⟨checks,rfl,rfl⟩ := h
      exact .joined start span checks
  · simp [live] at h

inductive Composed (ts : Array Token) (i : Nat) : Nat → String → Prop
  | single (part : NamePart ts i j w) : Composed ts i j w
  | qualified (head : NamePart ts i j a) (mark : ts[j]!.text = ":") (colon : ts[j+1]!.text = ":")
      (member : NamePart ts (j+2) k b) : Composed ts i k (a ++ "::" ++ b)

theorem composed (h : composed? ts i = some (end_,v)) : Composed ts i end_ v := by
  unfold composed? at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨⟨j,w⟩,head,h⟩ := Option.bind_eq_some.mp h
  have first := namePart head
  dsimp only at h
  split at h
  · rename_i marks
    obtain ⟨⟨k,m⟩,part,h⟩ := Option.bind_eq_some.mp h
    have member := namePart part
    have bound := member.bounds
    have a : j < ts.size := by omega
    have b : j+1 < ts.size := by omega
    simp only [getElem?_pos ts j a,getElem?_pos ts (j+1) b,Option.any_some,Bool.and_eq_true,beq_iff_eq,
      ←getElem!_pos ts j a,←getElem!_pos ts (j+1) b] at marks
    cases Option.some.inj h
    exact .qualified first marks.1 marks.2 member
  · simp only [pure_bind] at h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp h
    cases Option.some.inj eq
    exact .single first

theorem Composed.progress (h : Composed ts i j w) : i < j := by
  cases h with
  | single part => exact part.bounds.1
  | qualified head _ _ member => have := head.bounds; have := member.bounds; omega

def MoreCells (s : Cursor) (b : Bool) (t : Cursor) :=
  ((token s).text != "," && (token s).text != "]" && (token s).text != "<eof>") = b ∧ s = t

theorem moreCells_iff : Reads Frame.DeclarationFamily.moreCells s b t ↔ MoreCells s b t := by
  simp [Frame.DeclarationFamily.moreCells,MoreCells,and_assoc,exists_and_left,and_comm]

def ArgumentRow (s : Cursor) (v : String) (t : Cursor) :=
  if (token s).text = "(" then Grouped "(" ")" RowValue s v t
  else ∃ cells, Series RowValue MoreCells s cells t ∧ " ".intercalate cells = v

theorem argumentRow_iff : Reads Frame.DeclarationFamily.argumentRow s v t ↔ ArgumentRow s v t := by
  unfold Frame.DeclarationFamily.argumentRow ArgumentRow
  by_cases group : (token s).text = "("
  · simp [group,grouped_iff rowValue_iff,and_assoc,exists_and_left]
  · simp [group,series_as rowValue_iff moreCells_iff,and_assoc,exists_and_left]
    constructor
    · rintro ⟨xs,h,eq⟩; exact ⟨xs.toList,h,eq⟩
    · rintro ⟨xs,h,eq⟩; exact ⟨xs.toArray,h,eq⟩

theorem ArgumentRow.span (h : ArgumentRow s v t) : Span s t ∧ s.pos < t.pos := by
  unfold ArgumentRow at h
  split at h
  · exact h.span RowValue.span
  · obtain ⟨_,xs,_⟩ := h
    exact xs.span RowValue.span fun a => a.2 ▸ Span.refl

def Argument (bare : Bool) (s : Cursor) (v : String) (t : Cursor) :=
  match composed? s.tokens s.pos with
  | some (j,w) => ∃ fs, Fields {s with pos := j} fs t ∧ spelling w fs = v
  | none => Grouped "[" "]" ArgumentRow s v t bare

abbrev Actuals (packed : Bool) := RowCells (Argument packed) packed

theorem argument_iff : Reads (argument packed) s v t ↔ Argument packed s v t := by
  simp only [argument,Argument,reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left']
  cases composed? s.tokens s.pos with
  | none => exact grouped_iff argumentRow_iff
  | some part =>
    rcases part with ⟨j,w⟩
    change Reads (referenceFields w) {s with pos := j} v t ↔ _
    exact referenceFields_iff

theorem Argument.progress (x : Argument packed s v t) : Span s t ∧ s.pos < t.pos := by
  unfold Argument at x
  split at x
  · rename_i j w part
    obtain ⟨_,fields,_⟩ := x
    have forward := (composed part).progress
    have moved : Span s {s with pos := j} := ⟨rfl,Nat.le_of_lt forward⟩
    exact ⟨moved.trans fields.span,Nat.lt_of_lt_of_le forward fields.span.2⟩
  · exact Grouped.span x ArgumentRow.span

theorem Actuals.span (h : Actuals packed flag s xs t) : Span s t := by
  induction h with
  | nil => exact .refl
  | cons mark v _ ih => exact mark.span.trans (v.progress.1.trans ih)

theorem actuals_iff :
    Reads (Frame.Family.cells (argument packed) n #[] packed) s xs t ↔ Actuals packed false s xs.toList t ∧ xs.size = n :=
  fields_iff argument_iff

namespace Declared
open Frame (TemplateFormal)
open Frame.DeclarationFamily (Operand operand valueEnd actuals)

open Frame.DeclarationFamily (valueEnd lastPart partner? endAt atToken)

def Part (word : String) := ¬ lastPart word ∧ partner? word = none

inductive Run : Cursor → Cursor → Prop
  | stop : Run s s
  | next (valid : Part (token s).text) (rest : Run (advance s) t) : Run s t
  | group (ends_ : partner? (token s).text = some (token u).text)
      (inner : Run (advance s) u) (rest : Run (advance u) t) : Run s t

theorem Run.span (h : Run s t) : Span s t := by
  induction h with
  | stop => exact .refl
  | next _ _ ih => exact Span.advance.trans ih
  | group _ _ _ a b => exact (Span.advance.trans a).trans (Span.advance.trans b)

private theorem stopped (s : Cursor) (ok : valueEnd s.tokens bare outer first s.pos angle fuel = some j) :
    Run s {s with pos := j} := by
  induction fuel generalizing s j bare outer angle with
  | zero => simp [valueEnd] at ok
  | succ k ih =>
    rw [valueEnd] at ok
    dsimp only at ok
    split at ok
    · cases Option.some.inj ok; exact .stop
    · rename_i good
      split at ok
      · rename_i close pair
        cases inside : valueEnd s.tokens false false first (s.pos+1) 0 k with
        | none => simp [inside] at ok
        | some q =>
          by_cases end_ : (atToken s.tokens q).text = close <;> simp [inside,end_,guard] at ok
          let mid := {s with pos:=q}
          have paired : partner? (token s).text = some (token mid).text := by
            change partner? (atToken s.tokens s.pos).text = some (atToken s.tokens q).text
            rwa [end_]
          exact .group paired (ih (advance s) inside) (ih (advance mid) ok)
          contradiction
      · rename_i single
        apply Run.next
        · simp only [Bool.or_eq_true,not_or] at good
          exact ⟨good.1,single⟩
        · exact ih (advance s) ok

theorem run (s : Cursor) (bare) : Run s {s with pos := endAt bare s} := by
  unfold endAt
  cases found : valueEnd s.tokens bare true s.pos s.pos 0 s.tokens.size with
  | none => exact .stop
  | some j => exact stopped s found

def Capture (bare : Bool) (s t : Cursor) := endAt bare s ≠ s.pos ∧ {s with pos := endAt bare s} = t

theorem capture_iff : Reads (Frame.DeclarationFamily.valueSpan bare) s () t ↔ Capture bare s t := by
  by_cases h : endAt bare s = s.pos <;>
    simp [Frame.DeclarationFamily.valueSpan,Capture,h,and_assoc,exists_and_left]

theorem Capture.run (h : Capture b s t) : Run s t := by
  rw [←h.2]
  exact Declared.run _ _

theorem Capture.progress (h : Capture b s t) : Span s t ∧ s.pos < t.pos := by
  have a := h.run.span
  have ne := h.1
  have eq := congrArg Cursor.pos h.2
  exact ⟨a, Nat.lt_of_le_of_ne a.forward (Ne.symm (eq ▸ ne))⟩

private theorem Run.trans (first : Run s u) (rest : Run u t) : Run s t := by
  induction first with
  | stop => exact rest
  | next one _ ih => exact .next one (ih rest)
  | group pair inner _ _ ih => exact .group pair inner (ih rest)

private abbrev Segments := Series (fun s (_ : Unit) t => Capture false s t) (Probe true ",")

private theorem segments_iff :
    Reads (Frame.Family.series (Frame.DeclarationFamily.valueSpan false) (accept ",")) s xs t ↔
      Segments s xs.toList t := by
  apply series_as
  · intro s x t; cases x; exact capture_iff
  · intro s x t; exact probe_iff (enabled:=true)

def GroupedText (s t : Cursor) := ∃ xs, Segments s xs t

theorem GroupedText.run (h : GroupedText s t) : Run s t := by
  obtain ⟨xs, parts⟩ := h
  induction parts with
  | last one stop =>
    simp [Probe] at stop
    rw [←stop.2]
    exact one.run
  | next one more _ ih =>
    simp [Probe] at more
    rw [←more.2] at ih
    exact one.run.trans (.next (by simp [more.1, Part, lastPart, partner?]) ih)

def Textual (bare : Bool) (s : Cursor) (v : String) (t : Cursor) :=
  if (token s).text = "(" then ∃ u,
    GroupedText (advance s) u ∧ (token u).text = ")" ∧ advance u = t ∧
      Frame.DeclarationFamily.tokenText s t.pos = v
  else Argument bare s v t

theorem textual_iff : Reads (Frame.DeclarationFamily.textual bare) s v t ↔ Textual bare s v t := by
  by_cases left : (token s).text = "("
  · simp [Frame.DeclarationFamily.textual,Textual,left,and_assoc,exists_and_left]
    constructor
    · rintro ⟨xs,u,x,r,rfl,eq⟩; exact ⟨u,⟨xs.toList,segments_iff.mp x⟩,r,rfl,eq⟩
    · rintro ⟨u,⟨xs,x⟩,r,rfl,eq⟩; exact ⟨xs.toArray,u,segments_iff.mpr (by simpa using x),r,rfl,eq⟩
  · simp [Frame.DeclarationFamily.textual,Textual,left,argument_iff,and_assoc,exists_and_left]

theorem Textual.progress (h : Textual bare s v t) : Span s t ∧ s.pos < t.pos := by
  unfold Textual at h
  split at h
  · obtain ⟨_,inside,_,rfl,_⟩ := h
    have tail := inside.run.span.trans Span.advance
    exact ⟨Span.advance.trans tail,tail.2⟩
  · exact h.progress

def Spelling (capture bare : Bool) (s : Cursor) (text : String) (t : Cursor) :=
  if capture then Capture bare s t ∧ text = "" else Textual bare s text t

theorem spelling_iff : Reads (Frame.DeclarationFamily.spelling c b) s text t ↔ Spelling c b s text t := by
  cases c
  · exact textual_iff
  · simp [Frame.DeclarationFamily.spelling,Spelling,eq_comm,and_assoc,exists_and_left]
    intro _; exact ⟨fun ⟨_,v⟩ => capture_iff.mp v, fun h => ⟨(),capture_iff.mpr h⟩⟩

def Selected (f : TemplateFormal) (b : Bool) (s : Cursor) (x : Operand) (t : Cursor) :=
  Spelling f.input.captured (b || f.key == "..") s x.text t ∧ x = ⟨f.key,x.text,s,t,f.input,none⟩

theorem selected_iff : Reads (operand f b) s x t ↔ Selected f b s x t := by
  simp only [operand,Selected,reads_bind,reads_get,reads_pure,spelling_iff,and_assoc,exists_and_left,
    exists_eq_left',exists_eq_left]
  constructor
  · rintro ⟨v,_,val,rfl,rfl⟩; exact ⟨val,rfl⟩
  · rintro ⟨val,eq⟩; exact ⟨x.text,t,val,eq.symm,rfl⟩

theorem Selected.progress (h : Selected f b s x t) : Span s t ∧ s.pos < t.pos := by
  have q := h.1
  unfold Spelling at q
  split at q
  · exact q.1.progress
  · exact q.progress

inductive Chosen (paren : Bool) : Bool → List TemplateFormal → Cursor → List Operand → Cursor → Prop
  | nil : Chosen paren sep [] s [] s
  | cons (mark : Required sep "," s u) (item : Selected f (!paren && !rest.isEmpty) u x v)
      (more : Chosen paren paren rest v xs t) : Chosen paren sep (f::rest) s (x::xs) t

theorem Chosen.length (h : Chosen p sep params s xs t) : xs.length = params.length := by
  induction h <;> simp_all

theorem Chosen.keys (h : Chosen p sep params s xs t) : xs.map (·.key) = params.map (·.key) := by
  induction h with
  | nil => rfl
  | cons _ item _ ih => simp [ih,congrArg Operand.key item.2]

theorem Chosen.span (h : Chosen p sep params s xs t) : Span s t := by
  induction h with
  | nil => exact .refl
  | cons a b _ ih => exact (a.span.trans b.progress.1).trans ih

theorem chosen_iff : Reads (actuals p sep fs) s xs t ↔ Chosen p sep fs s xs t := by
  induction fs generalizing sep s xs with
  | nil =>
    simp only [actuals,reads_pure]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .nil
    · intro h; cases h; exact ⟨rfl,rfl⟩
  | cons f rest ih =>
    rw [actuals,require_then]
    simp only [reads_bind,selected_iff,reads_pure,and_assoc,exists_and_left]
    constructor
    · rintro ⟨u,mark,x,v,read,ys,w,more,rfl,rfl⟩
      exact .cons mark read (ih.mp more)
    · intro h
      cases h with
      | cons mark read more => exact ⟨_,mark,_,_,read,_,t,ih.mpr more,rfl,rfl⟩

end Declared

end ViveProofs.Parser.Family
