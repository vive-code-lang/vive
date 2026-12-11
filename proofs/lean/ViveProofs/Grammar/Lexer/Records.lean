-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Place

/-! Evidence for interpreting a shared scalar field as a value.
    The local record name must occur in a type or constructor position
    before the end of the ordinary function. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token)
open Vive.Surface.Frame (recordNames usesRecord recordHead hasValueTypes)

def CandidateRecord (ts : Array Token) (i : Nat) :=
  spelling ts i = "record" ∧ RecordHead ts i (hasValueTypes ts) CoreType

private theorem record_test (ts : Array Token) (i : Nat) :
    (spelling ts i == "record" && recordHead ts i false (hasValueTypes ts) Vive.Core.reservedTypeName) ↔
      CandidateRecord ts i := by
  have look (j) : (ts[j]?.map (·.text)).getD "" = spelling ts j := rfl
  by_cases record : spelling ts i = "record" <;>
    simp [recordHead,CandidateRecord,RecordHead,RecordMarkers,fields_iff _ _ reserved_iff,look,record]

def RecordLabel (ts : Array Token) (name : String) (start := 0) :=
  ∃ j, start ≤ j ∧ j+1 < ts.size ∧ CandidateRecord ts j ∧ spelling ts (j+1) = name

private theorem label_step (ts : Array Token) (name : String) (i : Nat) :
    RecordLabel ts name i ↔ i+1 < ts.size ∧
      ((CandidateRecord ts i ∧ spelling ts (i+1) = name) ∨ RecordLabel ts name (i+1)) := by
  constructor
  · rintro ⟨j,later,inside,hit⟩
    refine ⟨by omega,?_⟩
    by_cases eq : i = j
    · exact .inl (eq ▸ hit)
    · exact .inr ⟨j,by omega,inside,hit⟩
  · rintro ⟨inside,hit | ⟨j,later,live,hit⟩⟩
    · exact ⟨i,by omega,inside,hit⟩
    · exact ⟨j,by omega,live,hit⟩

private theorem labels (ts : Array Token) (i : Nat) (seen : Std.HashSet String) (name : String) :
    (recordNames ts (hasValueTypes ts) i seen).contains name ↔ seen.contains name ∨ RecordLabel ts name i := by
  rw [recordNames,label_step]
  split
  · rename_i inside
    rw [labels ts (i+1)]
    have first : i < ts.size := by omega
    rw [←spelling_at first,←spelling_at inside]
    by_cases here : CandidateRecord ts i
    · rw [if_pos ((record_test ts i).mpr here)]
      simp [inside,here,Std.HashSet.contains_insert,or_assoc,or_left_comm]
    · rw [if_neg (mt (record_test ts i).mp here)]
      simp [inside,here]
  · simp [*]
termination_by ts.size - i

theorem recordNames_iff : (recordNames ts (hasValueTypes ts)).contains name ↔ RecordLabel ts name := by
  simpa using labels ts 0 {} name

def TypeOrConstructor (ts : Array Token) (i : Nat) :=
  let prev := spelling ts (i-1)
  let next := spelling ts (i+1)
  prev ≠ "." ∧ next ≠ "." ∧ (prev ∈ [":","->"] ∨ next = "(" ∨
    (prev = "[" ∧ spelling ts (i-2) = "Result") ∨ (prev = "," ∧ next = "]"))

def nextDepth (word : String) (d : Nat) :=
  if word = "{" then d+1 else if word = "}" then d-1 else d

inductive RecordUse (ts : Array Token) : Nat → Nat → Prop
  | here (live : i+1 < ts.size) (ref : TypeOrConstructor ts i)
      (decl : RecordLabel ts (spelling ts i)) : RecordUse ts i depth
  | later (live : i+1 < ts.size) (open_ : nextDepth (spelling ts i) depth = 0 → spelling ts i ∉ [";","}"])
      (use : RecordUse ts (i+1) (nextDepth (spelling ts i) depth)) : RecordUse ts i depth

private theorem use_step : RecordUse ts i depth ↔ i+1 < ts.size ∧
    ((TypeOrConstructor ts i ∧ RecordLabel ts (spelling ts i)) ∨
      ((nextDepth (spelling ts i) depth = 0 → spelling ts i ∉ [";","}"]) ∧
        RecordUse ts (i+1) (nextDepth (spelling ts i) depth))) := by
  constructor
  · intro h
    cases h with
    | here a b c => exact ⟨a,.inl ⟨b,c⟩⟩
    | later a b c => exact ⟨a,.inr ⟨b,c⟩⟩
  · rintro ⟨a,⟨b,c⟩ | ⟨b,c⟩⟩
    · exact .here a b c
    · exact .later a b c

theorem usesRecord_iff (ts : Array Token) (i depth : Nat) :
    usesRecord ts (recordNames ts (hasValueTypes ts)) i depth ↔ RecordUse ts i depth := by
  rw [usesRecord,use_step]
  split
  · rename_i inside
    have first : i < ts.size := by omega
    simp only [inside,true_and,←spelling_at first,←spelling_at inside,←spelling_bang,
      Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,bne_iff_ne,beq_iff_eq,
      recordNames_iff,usesRecord_iff ts (i+1)]
    simp [TypeOrConstructor,nextDepth,and_assoc,or_assoc]
  · simp [*]
termination_by ts.size - i

end ViveProofs.Grammar.Lexer
