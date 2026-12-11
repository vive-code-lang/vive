-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Place

/-! Evidence for a value layout. A local declaration can refer to
    the record, or one of its fields can name a local value type.
    Type, expression and payload positions determine which names count. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token)
open Vive.Surface.Frame (TypeSite DataNames dataNames sumTags knownTags? inferredBinding usesType recordHead hasValueTypes)

def CandidateRecord (ts : Array Token) (i : Nat) :=
  spelling ts i = "record" ∧ RecordHead ts i (hasValueTypes ts) CoreType

private theorem record_test (ts : Array Token) (i : Nat) :
    (spelling ts i == "record" && recordHead ts i false (hasValueTypes ts) Vive.Core.reservedTypeName) ↔
      CandidateRecord ts i := by
  have look (j) : (ts[j]?.map (·.text)).getD "" = spelling ts j := rfl
  by_cases record : spelling ts i = "record" <;>
    simp [recordHead,CandidateRecord,RecordHead,RecordMarkers,fields_iff _ _ reserved_iff,look,record]

def DeclaredValue (ts : Array Token) (i : Nat) :=
  ¬CandidateRecord ts i ∧ ¬CoreType (spelling ts (i+1)) ∧
    (spelling ts i ∈ ["record","domain"] ∨ (spelling ts i = "sum" ∧
      Vive.Surface.validName (spelling ts (i+1)) ∧ spelling ts (i+2) = "{"))

def Label (ts : Array Token) (kind : Nat → Prop) (start : Nat) (name : String) :=
  ∃ j, start ≤ j ∧ j+1 < ts.size ∧ kind j ∧ spelling ts (j+1) = name

def RecordLabel (ts : Array Token) := Label ts (CandidateRecord ts) 0
def ValueLabel (ts : Array Token) := Label ts (DeclaredValue ts) 0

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

private theorem label_step (ts : Array Token) (kind : Nat → Prop) (i : Nat) (name : String) :
    Label ts kind i name ↔ i+1 < ts.size ∧
      ((kind i ∧ spelling ts (i+1) = name) ∨ Label ts kind (i+1) name) :=
  suffix_step ts.size i _

private theorem value_test (no : ¬CandidateRecord ts i) :
    ((spelling ts i == "record" || spelling ts i == "domain" ||
      (Vive.Surface.startsSum (spelling ts i) (spelling ts (i+1)) && ts[i+2]?.any (·.text == "{"))) &&
      !Vive.Core.reservedTypeName (spelling ts (i+1))) ↔ DeclaredValue ts i := by
  have brace : ts[i+2]?.any (·.text == "{") ↔ spelling ts (i+2) = "{" := by
    unfold spelling
    cases ts[i+2]? <;> simp
  simp only [DeclaredValue,Vive.Surface.startsSum,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true',←Bool.not_eq_true,reserved_iff,brace]
  simp [no,and_comm,and_assoc,or_assoc]

private theorem labels (ts : Array Token) (i : Nat) (seen : DataNames) (name : String) :
    let out := dataNames ts (hasValueTypes ts) i seen
    (out.records.contains name ↔ seen.records.contains name ∨ Label ts (CandidateRecord ts) i name) ∧
    (out.values.contains name ↔ seen.values.contains name ∨ Label ts (DeclaredValue ts) i name) := by
  rw [dataNames, label_step ts (CandidateRecord ts), label_step ts (DeclaredValue ts)]
  split
  · rename_i inside
    have first : i < ts.size := by omega
    rw [←spelling_at first,←spelling_at inside]
    dsimp only
    by_cases record : CandidateRecord ts i
    · have value : ¬DeclaredValue ts i := fun h => h.1 record
      rw [if_pos ((record_test ts i).mpr record)]
      simp only [(labels ts (i+1) _ name).1, (labels ts (i+1) _ name).2]
      simp [inside,record,value,Std.HashSet.contains_insert,or_assoc,or_left_comm]
    · rw [if_neg (mt (record_test ts i).mp record)]
      by_cases value : DeclaredValue ts i
      · rw [if_pos ((value_test record).mpr value)]
        simp only [(labels ts (i+1) _ name).1, (labels ts (i+1) _ name).2]
        simp [inside,record,value,Std.HashSet.contains_insert,or_assoc,or_left_comm]
      · rw [if_neg (mt (value_test record).mp value)]
        simpa [inside,record,value] using labels ts (i+1) seen name
  · simp [*]
termination_by ts.size - i

theorem recordNames_iff (name : String) :
    (dataNames ts (hasValueTypes ts)).records.contains name ↔ RecordLabel ts name := by
  simpa [RecordLabel] using (labels ts 0 {} name).1

theorem valueNames_iff (name : String) :
    (dataNames ts (hasValueTypes ts)).values.contains name ↔ ValueLabel ts name := by
  simpa [ValueLabel] using (labels ts 0 {} name).2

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

def TypeOrConstructor (ts : Array Token) (site : TypeSite) (i depth : Nat) : Prop :=
  let prev := spelling ts (i-1)
  let next := spelling ts (i+1)
  (next ≠ "(" ∨ site ≠ .function ∨ PlainCall ts i) ∧
    prev ≠ "." ∧ next ≠ "." ∧ (if site = .payload then depth > 1 else
      prev ∈ [":","->"] ∨ (site = .function ∧ next = "(") ∨
      (prev = "[" ∧ spelling ts (i-2) = "Result") ∨ (prev = "," ∧ next = "]"))

def nextDepth (word : String) (d : Nat) :=
  if word ∈ ["{","("] then d+1 else if word ∈ ["}",")"] then d-1 else d

inductive TypeUse (ts : Array Token) (label : String → Prop) (site : TypeSite) : Nat → Nat → Prop
  | here (live : i+1 < ts.size) (ref : TypeOrConstructor ts site i depth)
      (decl : label (spelling ts i)) : TypeUse ts label site i depth
  | later (live : i+1 < ts.size) (open_ : nextDepth (spelling ts i) depth = 0 → spelling ts i ∉ [";","}"])
      (use : TypeUse ts label site (i+1) (nextDepth (spelling ts i) depth)) : TypeUse ts label site i depth

private theorem use_step : TypeUse ts label site i depth ↔ i+1 < ts.size ∧
    ((TypeOrConstructor ts site i depth ∧ label (spelling ts i)) ∨
      ((nextDepth (spelling ts i) depth = 0 → spelling ts i ∉ [";","}"]) ∧
        TypeUse ts label site (i+1) (nextDepth (spelling ts i) depth))) := by
  constructor
  · intro h
    cases h with
    | here a b c => exact ⟨a,.inl ⟨b,c⟩⟩
    | later a b c => exact ⟨a,.inr ⟨b,c⟩⟩
  · rintro ⟨a,⟨b,c⟩ | ⟨b,c⟩⟩
    · exact .here a b c
    · exact .later a b c

theorem usesType_iff (ts : Array Token) (names : Std.HashSet String) (match_ : ∀ n, names.contains n ↔ label n)
    (site : TypeSite) (i depth : Nat) :
    usesType ts names (Thunk.mk fun _ => knownTags? ts) site i depth ↔
      TypeUse ts label site i depth := by
  rw [usesType,use_step]
  split
  · rename_i inside
    have first : i < ts.size := by omega
    simp only [inside,true_and,←spelling_at first,←spelling_at inside,←spelling_bang,
      Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,bne_iff_ne,beq_iff_eq,
      Thunk.get,knownTags_iff,match_,usesType_iff ts names match_ site (i+1)]
    cases site <;>
      simp [TypeOrConstructor,PlainCall,inferredBinding,←spelling_bang,nextDepth,and_assoc,or_assoc] <;>
      simp only [and_comm,and_left_comm,and_assoc]
  · simp [*]
termination_by ts.size - i

end ViveProofs.Grammar.Lexer
