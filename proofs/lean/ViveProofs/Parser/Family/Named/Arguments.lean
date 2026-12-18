-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Arguments
import ViveProofs.Parser.Family.Row

/-! A template takes a scalar cell or an ordered table of scalar and
    tuple rows. Delimiters preserve the row boundaries in the binding. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
namespace Declared
open Frame (TemplateFormal)
open Frame.DeclarationFamily (Operand operand valueEnd actuals defaultOperand defaultsHere boundSpelling)

open Frame.DeclarationFamily (valueEnd lastPart partner? valueExtent atToken)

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

theorem run (s : Cursor) (bare) (text := false) : Run s {s with pos := (valueExtent bare s text).1} := by
  unfold valueExtent
  dsimp only
  generalize (if text then (Frame.DeclarationFamily.inputTypes? s.tokens s.pos).getD 0 else 0) = angle
  cases found : valueEnd s.tokens bare true s.pos s.pos angle s.tokens.size with
  | none => exact .stop
  | some j => exact stopped s found

def Capture (bare : Bool) (s t : Cursor) (text := false) := (valueExtent bare s text).1 ≠ s.pos ∧ {s with pos := (valueExtent bare s text).1} = t

theorem capture_iff : Reads (Frame.DeclarationFamily.valueSpan bare text) s () t ↔ Capture bare s t text := by
  by_cases h : (valueExtent bare s text).1 = s.pos <;>
    simp [Frame.DeclarationFamily.valueSpan,Capture,h,and_assoc,exists_and_left]

theorem Capture.run (h : Capture b s t text) : Run s t := by
  rw [←h.2]
  exact Declared.run _ _ _

theorem Capture.progress (h : Capture b s t text) : Span s t ∧ s.pos < t.pos := by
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

open Frame.DeclarationFamily in
/-- Text and marks advance by the same distance on every prefix. -/
theorem origin_width (row : Frame.RowOrigin) (s : Cursor) (stop : Nat) :
    (originSpan row s stop).1 = (tokenText s stop).length := by
  unfold tokenText originSpan tokenSpan
  dsimp only
  split
  · rename_i one
    rw [beq_iff_eq.mp one,Nat.fold_succ]
    simp
  · generalize stop-s.pos = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.fold_succ,Nat.fold_succ]
      dsimp only
      split <;> rw [ih] <;> simp

def Textual (s : Cursor) (v : String) (t : Cursor) :=
  if (token s).text = "(" then ∃ u,
    GroupedText (advance s) u ∧ (token u).text = ")" ∧ advance u = t ∧
      Frame.DeclarationFamily.invalidOperand? s t.pos = none ∧ Frame.DeclarationFamily.tokenText s t.pos = v
  else Capture true s t true ∧ (t.pos = s.pos+1 → Frame.DeclarationFamily.atom (token s)) ∧
    Frame.DeclarationFamily.invalidOperand? s t.pos = none ∧ Frame.DeclarationFamily.tokenText s t.pos = v

theorem textual_iff : Reads Frame.DeclarationFamily.textual s v t ↔ Textual s v t := by
  by_cases left : (token s).text = "(" <;>
    simp [Frame.DeclarationFamily.textual,Textual,left,reads_ite,and_assoc,exists_and_left]
  · constructor
    · rintro ⟨xs,u,x,r,rest⟩
      cases ok : Frame.DeclarationFamily.invalidOperand? s (advance u).pos <;> simp [ok] at rest
      obtain ⟨eq,rfl⟩ := rest
      exact ⟨u,⟨xs.toList,segments_iff.mp x⟩,r,rfl,ok,eq⟩
    · rintro ⟨u,⟨xs,x⟩,r,rfl,ok,eq⟩
      exact ⟨xs.toArray,u,segments_iff.mpr (by simpa using x),r,by simp [ok,eq]⟩
  · constructor
    · rintro ⟨_,u,pass,atom,rest⟩
      cases ok : Frame.DeclarationFamily.invalidOperand? s u.pos <;> simp [ok] at rest
      obtain ⟨eq,rfl⟩ := rest
      exact ⟨capture_iff.mp pass,atom,ok,eq⟩
    · rintro ⟨pass,atom,ok,eq⟩
      exact ⟨(),_,capture_iff.mpr pass,atom,by simp [ok,eq]⟩

theorem Textual.progress (h : Textual s v t) : Span s t ∧ s.pos < t.pos := by
  unfold Textual at h
  split at h
  · obtain ⟨_,inside,_,rfl,_⟩ := h
    have tail := inside.run.span.trans Span.advance
    exact ⟨Span.advance.trans tail,tail.2⟩
  · exact h.1.progress

def Spelling (input : Frame.TemplateInput) (bare : Bool) (s : Cursor) (text : String) (t : Cursor) :=
  if input.captured then Capture bare s t ∧
    text = (if input matches .capture .constant then Frame.DeclarationFamily.tokenText s t.pos else "")
  else Textual s text t

theorem spelling_iff : Reads (Frame.DeclarationFamily.spelling c b) s text t ↔ Spelling c b s text t := by
  unfold Frame.DeclarationFamily.spelling Spelling
  split
  · simp [reads_bind,reads_get,reads_pure,and_assoc,exists_and_left,eq_comm (a:=text)]
    constructor
    · rintro ⟨_,_,read,rfl,eq⟩; exact ⟨capture_iff.mp read,eq⟩
    · rintro ⟨read,eq⟩; exact ⟨(),t,capture_iff.mpr read,rfl,eq⟩
  · exact textual_iff

def Selected (f : TemplateFormal) (b : Bool) (s : Cursor) (x : Operand) (t : Cursor) :=
  ∃ raw, Spelling f.input (b || f.key == "..") s raw t ∧ x = ⟨f,boundSpelling f raw,s,t,none⟩

theorem selected_iff : Reads (operand f b) s x t ↔ Selected f b s x t := by
  simp only [operand,Selected,reads_bind,reads_get,reads_pure,spelling_iff,and_assoc,exists_and_left,
    exists_eq_left',exists_eq_left]
  constructor
  · rintro ⟨v,_,val,rfl,rfl⟩; exact ⟨v,val,rfl⟩
  · rintro ⟨v,val,eq⟩; exact ⟨v,t,val,eq.symm,rfl⟩

theorem Selected.progress (h : Selected f b s x t) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨_,q,_⟩ := h
  unfold Spelling at q
  split at q
  · exact q.1.progress
  · exact q.progress

/-- Only a declared default can supply an operand without caller tokens. -/
def Default (s : Cursor) (f : TemplateFormal) (x : Operand) :=
  ∃ src, f.default? = some src ∧ '\n' ∉ src.toList ∧ x = ⟨f,boundSpelling f src,s,s,some {}⟩

theorem default_iff : defaultOperand s f = some x ↔ Default s f x := by
  cases h : f.default? <;> simp [defaultOperand,Default,h,Option.bind_eq_bind,Option.bind_eq_some,eq_comm (a:=x),guard,Bool.eq_false_iff,Text.contains_iff]

def Defaults (s : Cursor) : List TemplateFormal → List Operand → Prop
  | [], xs => xs = []
  | f::fs, xs => ∃ x, Default s f x ∧ ∃ ys, Defaults s fs ys ∧ xs = x :: ys

theorem defaults_iff : fs.mapM (defaultOperand s) = some xs ↔ Defaults s fs xs := by
  induction fs generalizing xs with
  | nil => simp [Defaults,eq_comm]
  | cons f fs ih =>
    simp [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some,default_iff,ih,Defaults,eq_comm (a:=xs)]

theorem Defaults.keys (h : Defaults s fs xs) : xs.map (·.key) = fs.map (·.key) := by
  induction fs generalizing xs with
  | nil => cases h; rfl
  | cons f fs ih =>
    obtain ⟨_,⟨_,_,_,rfl⟩,_,rest,rfl⟩ := h
    exact congrArg (f.key :: ·) (ih rest)

inductive Chosen (paren : Bool) : Bool → Nat → List TemplateFormal → Cursor → List Operand → Cursor → Prop
  | nil : Chosen paren sep n [] s [] s
  | omitted (stop : defaultsHere paren n f s) (tail : Defaults s (f::fs) xs) : Chosen paren sep n (f::fs) s xs s
  | cons (written : ¬defaultsHere paren n f s) (mark : Required sep "," s u) (item : Selected f (!paren && n > 1) u x v)
      (more : Chosen paren paren (n-1) rest v xs t) : Chosen paren sep n (f::rest) s (x::xs) t

theorem Chosen.keys (h : Chosen p sep n params s xs t) : xs.map (·.key) = params.map (·.key) := by
  induction h with
  | nil => rfl
  | omitted _ tail => exact tail.keys
  | cons _ _ item _ ih => obtain ⟨_,_,rfl⟩ := item; simp [ih]

theorem Chosen.length (h : Chosen p sep n params s xs t) : xs.length = params.length := by
  simpa using congrArg List.length h.keys

theorem Chosen.span (h : Chosen p sep n params s xs t) : Span s t := by
  induction h with
  | nil => exact .refl
  | omitted => exact .refl
  | cons _ a b _ ih => exact (a.span.trans b.progress.1).trans ih

private theorem chosen_go (rev : List Operand) :
    Reads (actuals.go p sep n fs rev) s xs t ↔
    ∃ ys, Chosen p sep n fs s ys t ∧ rev.reverseAux ys = xs := by
  induction fs generalizing sep n s rev with
  | nil =>
    simp only [actuals.go,reads_pure]
    constructor
    · rintro ⟨eq,rfl⟩; exact ⟨[],.nil,eq⟩
    · rintro ⟨_,h,eq⟩; cases h; exact ⟨eq,rfl⟩
  | cons f rest ih =>
    rw [actuals.go]
    simp only [reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left']
    by_cases stop : defaultsHere p n f s
    · simp only [stop,↓reduceIte]
      constructor
      · intro h
        split at h
        · rename_i ys eq
          obtain ⟨joined,rfl⟩ := (reads_pure _).mp h
          exact ⟨ys,.omitted stop (defaults_iff.mp eq),joined⟩
        · simp at h
      · rintro ⟨ys,h,eq⟩
        cases h with
        | omitted _ tail => simp only [defaults_iff.mpr tail,reads_pure,eq,and_self]
        | cons explicit => contradiction
    · simp only [if_neg stop,reads_bind,actuals.next,require_then,selected_iff,ih]
      constructor
      · rintro ⟨x,v,⟨u,mark,read⟩,ys,more,eq⟩
        exact ⟨x::ys,.cons stop mark read more,eq⟩
      · rintro ⟨ys,h,eq⟩
        cases h with
        | omitted => contradiction
        | cons _ mark read more => exact ⟨_,_,⟨_,mark,read⟩,_,more,eq⟩

theorem chosen_iff : Reads (actuals p sep n fs) s xs t ↔ Chosen p sep n fs s xs t := by
  simp [actuals,chosen_go]

end Declared

end ViveProofs.Parser.Family
