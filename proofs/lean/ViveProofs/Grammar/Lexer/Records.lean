-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Place

/-! Evidence for interpreting a shared scalar field as a value.
    The local record name must occur in a type or constructor position
    before the end of a value declaration. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token)
open Vive.Surface.Frame (recordNames sumTags knownTags? inferredBinding usesRecord recordHead hasValueTypes)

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

private theorem suffix_step (size i : Nat) (hit : Nat → Prop) :
    (∃ j, i ≤ j ∧ j+1 < size ∧ hit j) ↔
      i+1 < size ∧ (hit i ∨ ∃ j, i+1 ≤ j ∧ j+1 < size ∧ hit j) := by
  constructor
  · rintro ⟨j,later,inside,hit⟩
    refine ⟨by omega,?_⟩
    by_cases eq : i = j
    · exact .inl (eq ▸ hit)
    · exact .inr ⟨j,by omega,inside,hit⟩
  · rintro ⟨inside,hit | ⟨j,later,live,hit⟩⟩
    · exact ⟨i,by omega,inside,hit⟩
    · exact ⟨j,by omega,live,hit⟩

private theorem label_step (ts : Array Token) (name : String) (i : Nat) :
    RecordLabel ts name i ↔ i+1 < ts.size ∧
      ((CandidateRecord ts i ∧ spelling ts (i+1) = name) ∨ RecordLabel ts name (i+1)) :=
  suffix_step ts.size i _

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

def tagDepth (ts : Array Token) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let d := tagDepth ts i
    let t := spelling ts i
    if d = 0 then
      if t = "{" ∧ spelling ts (i-2) = "sum" ∧ Vive.Surface.validName (spelling ts (i-1)) then 1 else 0
    else if t = "(" then d+1 else if t ∈ [")","}"] then d-1 else d

def TagLabel (ts : Array Token) (name : String) (start := 0) :=
  ∃ j, start ≤ j ∧ j+1 < ts.size ∧ tagDepth ts j = 1 ∧
    Vive.Surface.validName (spelling ts j) ∧ spelling ts j = name

private theorem tag_step (ts : Array Token) (name : String) (i : Nat) :
    TagLabel ts name i ↔ i+1 < ts.size ∧
      ((tagDepth ts i = 1 ∧ Vive.Surface.validName (spelling ts i) ∧ spelling ts i = name) ∨ TagLabel ts name (i+1)) :=
  suffix_step ts.size i _

private theorem tags (ts : Array Token) (i : Nat) (seen : Std.HashSet String) (name : String) :
    (sumTags ts i (tagDepth ts i) seen).contains name ↔ seen.contains name ∨ TagLabel ts name i := by
  rw [sumTags,tag_step]
  split
  · rename_i inside
    have first : i < ts.size := by omega
    rw [←spelling_at first,←spelling_bang,←spelling_bang]
    have next : (if tagDepth ts i == 0 then
        (if spelling ts i == "{" && Vive.Surface.startsSum (spelling ts (i-2)) (spelling ts (i-1)) then 1 else 0)
      else if spelling ts i == "(" then tagDepth ts i+1
      else if spelling ts i == ")" || spelling ts i == "}" then tagDepth ts i-1 else tagDepth ts i) =
        tagDepth ts (i+1) := by simp [tagDepth,Vive.Surface.startsSum]
    dsimp only
    rw [next,tags ts (i+1)]
    by_cases level : tagDepth ts i = 1 <;> by_cases valid : Vive.Surface.validName (spelling ts i) <;>
      simp [inside,level,valid,Std.HashSet.contains_insert,or_assoc,or_left_comm]
  · simp [*]
termination_by ts.size - i

def OutcomeTag (ts : Array Token) (n : String) := n ∈ ["Ok","Err"] ∨ TagLabel ts n

theorem sumTags_iff : (sumTags ts).contains name ↔ OutcomeTag ts name := by
  simpa [OutcomeTag,tagDepth,Std.HashSet.contains_insert,eq_comm (b := name)] using tags ts 0 {"Ok","Err"} name

def Imported (ts : Array Token) := ∃ j, ∃ h : j < ts.size, ts[j].text = "import"

def PlainCall (ts : Array Token) (i : Nat) :=
  (spelling ts (i-1) = ":=" ∧ spelling ts (i-3) ∈ ["{",";","}"]) ∨
    (¬Imported ts ∧ ¬OutcomeTag ts (spelling ts i))

private theorem knownTags_iff :
    (knownTags? ts).any (fun labels => !labels.contains name) ↔
      ¬Imported ts ∧ ¬OutcomeTag ts name := by
  unfold knownTags?
  have imports : ts.any (·.text == "import") ↔ Imported ts := by
    simp only [Array.any_eq_true,beq_iff_eq,Imported]
  split
  · rename_i h
    simp [imports.mp h]
  · rename_i h
    simp only [Option.any_some,Bool.not_eq_true',←Bool.not_eq_true,sumTags_iff,
      mt imports.mpr h,not_false_eq_true,true_and]

def TypeOrConstructor (ts : Array Token) (payload : Bool) (i depth : Nat) : Prop :=
  let prev := spelling ts (i-1)
  let next := spelling ts (i+1)
  (next ≠ "(" ∨ payload = true ∨ PlainCall ts i) ∧
    prev ≠ "." ∧ next ≠ "." ∧ (if payload then depth > 1 else prev ∈ [":","->"] ∨ next = "(" ∨
    (prev = "[" ∧ spelling ts (i-2) = "Result") ∨ (prev = "," ∧ next = "]"))

def nextDepth (word : String) (d : Nat) :=
  if word ∈ ["{","("] then d+1 else if word ∈ ["}",")"] then d-1 else d

inductive RecordUse (ts : Array Token) (payload : Bool) : Nat → Nat → Prop
  | here (live : i+1 < ts.size) (ref : TypeOrConstructor ts payload i depth)
      (decl : RecordLabel ts (spelling ts i)) : RecordUse ts payload i depth
  | later (live : i+1 < ts.size) (open_ : nextDepth (spelling ts i) depth = 0 → spelling ts i ∉ [";","}"])
      (use : RecordUse ts payload (i+1) (nextDepth (spelling ts i) depth)) : RecordUse ts payload i depth

private theorem use_step : RecordUse ts payload i depth ↔ i+1 < ts.size ∧
    ((TypeOrConstructor ts payload i depth ∧ RecordLabel ts (spelling ts i)) ∨
      ((nextDepth (spelling ts i) depth = 0 → spelling ts i ∉ [";","}"]) ∧
        RecordUse ts payload (i+1) (nextDepth (spelling ts i) depth))) := by
  constructor
  · intro h
    cases h with
    | here a b c => exact ⟨a,.inl ⟨b,c⟩⟩
    | later a b c => exact ⟨a,.inr ⟨b,c⟩⟩
  · rintro ⟨a,⟨b,c⟩ | ⟨b,c⟩⟩
    · exact .here a b c
    · exact .later a b c

theorem usesRecord_iff (ts : Array Token) (payload : Bool) (i depth : Nat) :
    usesRecord ts (recordNames ts (hasValueTypes ts)) (Thunk.mk fun _ => knownTags? ts) payload i depth ↔
      RecordUse ts payload i depth := by
  rw [usesRecord,use_step]
  split
  · rename_i inside
    have first : i < ts.size := by omega
    simp only [inside,true_and,←spelling_at first,←spelling_at inside,←spelling_bang,
      Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,bne_iff_ne,beq_iff_eq,
      Thunk.get,knownTags_iff,recordNames_iff,usesRecord_iff ts payload (i+1)]
    cases payload <;>
      simp [TypeOrConstructor,PlainCall,inferredBinding,←spelling_bang,nextDepth,and_assoc,or_assoc] <;>
      simp only [and_comm,and_left_comm,and_assoc]
  · simp [*]
termination_by ts.size - i

end ViveProofs.Grammar.Lexer
