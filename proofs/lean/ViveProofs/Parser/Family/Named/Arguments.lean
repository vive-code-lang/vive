-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Arguments
import ViveProofs.Parser.Family.Row

/-! A template takes a scalar cell or an ordered table of scalar and
    tuple rows. Delimiters preserve the row boundaries in the binding. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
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

theorem stopped (s : Cursor) (ok : valueEnd s.tokens bare outer first s.pos angle fuel typed = some j) :
    Run s {s with pos := j} := by
  induction fuel generalizing s j bare outer angle typed with
  | zero => simp [valueEnd] at ok
  | succ k ih =>
    rw [valueEnd] at ok
    dsimp only at ok
    split at ok
    · split at ok
      · contradiction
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
        · split at ok
          · obtain ⟨_,_,step⟩ := Option.bind_eq_some.mp ok
            exact ih (advance s) step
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

def Textual (s : Cursor) (v : String) (t : Cursor) :=
  if (token s).text = "(" then ∃ u,
    GroupedText (advance s) u ∧ (token u).text = ")" ∧ advance u = t ∧
      Frame.DeclarationFamily.tokenText s t.pos = v
  else Capture true s t ∧ Frame.DeclarationFamily.tokenText s t.pos = v

theorem textual_iff : Reads Frame.DeclarationFamily.textual s v t ↔ Textual s v t := by
  by_cases left : (token s).text = "("
  · simp [Frame.DeclarationFamily.textual,Textual,left,and_assoc,exists_and_left]
    constructor
    · rintro ⟨xs,u,x,r,rfl,eq⟩; exact ⟨u,⟨xs.toList,segments_iff.mp x⟩,r,rfl,eq⟩
    · rintro ⟨u,⟨xs,x⟩,r,rfl,eq⟩; exact ⟨xs.toArray,u,segments_iff.mpr (by simpa using x),r,rfl,eq⟩
  · simp [Frame.DeclarationFamily.textual,Textual,left,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,_,ok,rfl,eq⟩; exact ⟨capture_iff.mp ok,eq⟩
    · rintro ⟨ok,eq⟩; exact ⟨(),_,capture_iff.mpr ok,rfl,eq⟩

theorem Textual.progress (h : Textual s v t) : Span s t ∧ s.pos < t.pos := by
  unfold Textual at h
  split at h
  · obtain ⟨_,inside,_,rfl,_⟩ := h
    have tail := inside.run.span.trans Span.advance
    exact ⟨Span.advance.trans tail,tail.2⟩
  · exact h.1.progress

def Spelling (capture bare : Bool) (s : Cursor) (text : String) (t : Cursor) :=
  if capture then Capture bare s t ∧ text = "" else Textual s text t

theorem spelling_iff : Reads (Frame.DeclarationFamily.spelling c b) s text t ↔ Spelling c b s text t := by
  cases c
  · exact textual_iff
  · simp [Frame.DeclarationFamily.spelling,Spelling,eq_comm,and_assoc,exists_and_left]
    intro _; exact ⟨fun ⟨_,v⟩ => capture_iff.mp v, fun h => ⟨(),capture_iff.mpr h⟩⟩

def Selected (f : TemplateFormal) (b : Bool) (s : Cursor) (x : Operand) (t : Cursor) :=
  Spelling f.input.captured (b || f.key == "..") s x.text t ∧ x = ⟨f,x.text,s,t,none⟩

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
  | cons _ item _ ih => simp [ih,congrArg (fun (x : Operand) => x.key) item.2]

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
