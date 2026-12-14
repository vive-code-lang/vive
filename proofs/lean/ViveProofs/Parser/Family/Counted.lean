-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Number
import ViveProofs.Parser.Family.Table
import ViveProofs.Parser.Layout.Static.Binding
import ViveProofs.Parser.Layout.Calls.Runs

/-! A static range selects one scalar row per integer in its interval. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def NumericBound (scope : Option Frame.Family.Scope) (s : Cursor) (n : Nat) :=
  let name := (token s).text
  let text := (scope.map fun env => if Vive.Identifier.valid name then env.collection name else name).getD name
  text.front.isDigit ∧ Grammar.Lexical.Integer text n

def EvaluatedBound (codes : Frame.StaticWord.Scope) (s : Cursor) (size n : Nat) :=
  let site := s.tokens[s.pos]!.toSite
  ∃ stop, Layout.Calls.Run (s.pos+size) (fun i => s.tokens[i]?.any (·.text != "<eof>")) s.pos stop ∧
    ∃ v, Layout.Static.NamedValue codes s.path (s.tokens.extract s.pos stop) site v ∧ 0 ≤ v.number ∧ v.number.toNat = n

private theorem evaluated_iff :
    Frame.Family.Range.value codes s size = .ok n ↔ EvaluatedBound codes s size n := by
  simp [Frame.Family.Range.value,EvaluatedBound,←Layout.Calls.through_iff (Nat.le_add_right s.pos size),Layout.bind_result,
    Layout.Static.named_iff,pure,Except.pure]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  split <;> simp_all [failAt] <;> omega

def RangeBound (scope : Option Frame.Family.Scope) (s : Cursor) (n : Nat) :=
  match scope with
  | none => NumericBound none s n
  | some env =>
    match Frame.Family.Range.extra? s.tokens s.pos with
    | none => NumericBound scope s n
    | some extra => EvaluatedBound env.constants s (extra+1) n

def afterBound (scope : Option Frame.Family.Scope) (s : Cursor) :=
  {s with pos := s.pos+Frame.Family.rangeWidth scope s}

private theorem afterBound_span (scope) (s : Cursor) :
    Span s (afterBound scope s) ∧ s.pos < (afterBound scope s).pos := by
  have yes : s.pos < (afterBound scope s).pos := by
    simp [afterBound,Frame.Family.rangeWidth]
    split <;> omega
  exact ⟨⟨rfl,Nat.le_of_lt yes⟩,yes⟩

abbrev RangeMark (t : Token) := t.text = ".." ∨ t.text = "..="

def groupDepth (ts : Array Token) : Nat → Nat
  | 0 => 0
  | i+1 => Frame.Logical.Rows.depthAfter ts[i]!.text (groupDepth ts i)

/-- Scanning backward agrees with counting open parentheses from the start. -/
theorem openAt_iff (ts : Array Token) (i n : Nat) :
    Frame.Family.openAt ts i n ↔ n < groupDepth ts i := by
  induction i generalizing n with
  | zero => simp [Frame.Family.openAt,groupDepth]
  | succ i ih =>
    rw [Frame.Family.openAt,groupDepth]
    dsimp only [Frame.Logical.Rows.depthAfter]
    split
    · simp_all <;> omega
    · split <;> simp_all <;> omega

def ExplicitRange (s : Cursor) (scope : Option Frame.Family.Scope := none) :=
  let i := s.pos+Frame.Family.rangeWidth scope s
  let t := token s (Frame.Family.rangeWidth scope s)
  RangeMark t ∧ s.tokens[i]?.isSome ∧ (s.tokens[i-1]!.line = t.line ∨ 0 < groupDepth s.tokens i)

def RangeStart (scope : Option Frame.Family.Scope) (s : Cursor) (lo : Nat) (dots : Cursor) :=
  if RangeMark (token s) then 0 = lo ∧ s = dots
  else ExplicitRange s scope ∧ RangeBound scope s lo ∧ afterBound scope s = dots

def Counted (arity : Nat) (s : Cursor) (rows : Array (Array String)) (t : Cursor)
    (scope : Option Frame.Family.Scope := none) :=
  arity = 1 ∧ ∃ lo dots hi, RangeStart scope s lo dots ∧ RangeBound scope (advance dots) hi ∧
    afterBound scope (advance dots) = t ∧ Frame.Family.rangeRows lo (hi + ((token dots).text == "..=").toNat) = rows

theorem ordinal_at (lo hi i : Nat) :
    (Frame.Family.rangeRows lo hi)[i]? = if i < hi-lo then some #[toString (lo+i)] else none := by
  simp [Frame.Family.rangeRows,Array.getElem?_ofFn]

def SelectRows (scope : Option Frame.Family.Scope) (tuple : Bool) (arity : Nat) (s : Cursor)
    (rows : Array (Array String)) (t : Cursor) :=
  Counted arity s rows t scope ∨ (¬RangeMark (token s) ∧ ¬ExplicitRange s scope) ∧ Table scope tuple arity s rows t

private theorem numericBound_iff :
    Reads (Frame.Family.numericBound scope part) s n t ↔ NumericBound scope s n ∧ advance s = t := by
  simp [Frame.Family.numericBound,NumericBound,reads_ite,integer_read,and_assoc,exists_and_left]

private theorem rangeBound_iff :
    Reads (Frame.Family.rangeBound scope part) s n t ↔ RangeBound scope s n ∧ afterBound scope s = t := by
  cases scope with
  | none => simpa [Frame.Family.rangeBound,RangeBound,afterBound,Frame.Family.rangeWidth,advance] using
      (numericBound_iff (scope:=none) (s:=s) (part:=part) (n:=n) (t:=t))
  | some env =>
    simp only [Frame.Family.rangeBound,RangeBound,afterBound,Frame.Family.rangeWidth,
      Option.isSome_some,if_true,reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left,exists_eq_left']
    cases extra : Frame.Family.Range.extra? s.tokens s.pos
    · simp [extra,numericBound_iff,advance]
    · rename_i width
      simp only [←evaluated_iff,extra,Option.getD_some]
      cases result : Frame.Family.Range.value env.constants s (width+1) with
      | ok v =>
        change (EStateM.Result.ok v _ = .ok n t) ↔ _
        simp
      | error m =>
        change (EStateM.Result.error m _ = .ok n t) ↔ _
        simp

private theorem mark_iff : Frame.Family.rangeMark t ↔ RangeMark t := by
  simp [Frame.Family.rangeMark,RangeMark]

private theorem explicit_iff :
    Frame.Family.explicitRange s.tokens (s.pos+Frame.Family.rangeWidth scope s) ↔ ExplicitRange s scope := by
  cases hit : s.tokens[s.pos + Frame.Family.rangeWidth scope s]? <;>
    simp [Frame.Family.explicitRange,openAt_iff,ExplicitRange,mark_iff,token,hit]

theorem selectRows_iff :
    Reads (Frame.Family.selection scope tuple n) s rows t ↔ SelectRows scope tuple n s rows t := by
  by_cases fromZero : Frame.Family.rangeMark (token s) = true
  · simp [Frame.Family.selection,SelectRows,Counted,RangeStart,←mark_iff,fromZero,rangeBound_iff,reads_ite,and_assoc,exists_and_left]
  · cases start : Frame.Family.explicitRange s.tokens (s.pos+Frame.Family.rangeWidth scope s)
    all_goals simp [Frame.Family.selection,SelectRows,Counted,RangeStart,←mark_iff,fromZero,←explicit_iff,start,
      rangeBound_iff,reads_ite,table_iff,and_assoc,exists_and_left]
    constructor
    · rintro ⟨lo,a,one,b⟩; exact ⟨one,lo,a,b⟩
    · rintro ⟨one,lo,a,b⟩; exact ⟨lo,a,one,b⟩

theorem SelectRows.span (h : SelectRows scope tuple n s rows t) (positive : 0 < n) : Span s t ∧ s.pos < t.pos := by
  rcases h with ⟨_,_,dots,_,lo,_,rfl,_⟩ | ⟨_,lit⟩
  · have before : Span s dots := by
      unfold RangeStart at lo
      split at lo
      · rw [← lo.2]; exact .refl
      · rw [← lo.2.2]; exact (afterBound_span ..).1
    have next := before.trans .advance
    have end_ := afterBound_span scope (advance dots)
    exact ⟨next.trans end_.1,Nat.lt_of_le_of_lt next.forward end_.2⟩
  · exact lit.span positive

theorem SelectRows.width (h : SelectRows scope tuple n s rows t) (positive : 0 < n)
    (present : xs ∈ rows.toList) : xs.size = n := by
  rcases h with ⟨rfl,_,_,_,_,_,_,rfl⟩ | ⟨_,lit⟩
  · simp only [Frame.Family.rangeRows,Array.toList_ofFn,List.mem_ofFn] at present
    obtain ⟨_,rfl⟩ := present
    simp
  · exact lit.width positive present

end ViveProofs.Parser.Family
