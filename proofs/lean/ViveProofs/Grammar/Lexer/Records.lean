-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Boundaries

/-! Evidence for a value layout. A local declaration can refer to
    the record, or one of its fields can name a local value type.
    Type, expression and payload positions determine which names count. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token)
open Vive.Surface.Frame (TypeSite DataNames addDataName valueHeads sumTags knownTags? inferredBinding typeUse visitTypes usesType recordHead hasValueTypes)

def CandidateRecord (ts : Array Token) (i : Nat) :=
  spelling ts i = "record" ∧ RecordHead ts i (hasValueTypes ts) CoreType

private theorem record_test (ts : Array Token) (i : Nat) :
    (spelling ts i == "record" && recordHead ts i false (hasValueTypes ts) Vive.Core.reservedTypeName) ↔
      CandidateRecord ts i := by
  have look (j) : (ts[j]?.map (·.text)).getD "" = spelling ts j := rfl
  by_cases record : spelling ts i = "record" <;>
    simp [recordHead,CandidateRecord,RecordHead,RecordMarkers,fields_iff _ _ reserved_iff,look,record]

def RecordAt (ts : Array Token) (start : Nat) := CandidateRecord ts (keywordAt ts start)

def DeclaredValue (ts : Array Token) (start : Nat) :=
  let j := keywordAt ts start
  ¬RecordAt ts start ∧ ¬CoreType (spelling ts (j+1)) ∧
    (spelling ts j = "record" ∨ ValueTypeHead ts start)

def Label (ts : Array Token) (kind : Nat → Prop) (name : String) :=
  ∃ i, Head ts i ∧ kind i ∧ spelling ts (keywordAt ts i+1) = name

def RecordLabel (ts : Array Token) := Label ts (RecordAt ts)
def ValueLabel (ts : Array Token) := Label ts (DeclaredValue ts)

private theorem added (ts : Array Token) (i : Nat) (seen : DataNames) (name : String) :
    let hit := spelling ts (keywordAt ts i+1) = name
    let out := addDataName ts (hasValueTypes ts) seen i
    (out.records.contains name ↔ seen.records.contains name ∨ (RecordAt ts i ∧ hit)) ∧
    (out.values.contains name ↔ seen.values.contains name ∨ (DeclaredValue ts i ∧ hit)) := by
  have look (j) : (ts[j]?.map (·.text)).getD "" = spelling ts j := rfl
  simp only [addDataName,head_eq,←spelling_bang,look]
  by_cases record : RecordAt ts i
  · have value : ¬DeclaredValue ts i := fun h => h.1 record
    rw [if_pos ((record_test ts _).mpr record)]
    simp [record,value,Std.HashSet.contains_insert,or_comm]
  · rw [if_neg (mt (record_test ts _).mp record)]
    have test : ((spelling ts (keywordAt ts i) == "record" || Vive.Surface.Frame.valueTypeHead ts i) &&
        !Vive.Core.reservedTypeName (spelling ts (keywordAt ts i+1))) ↔ DeclaredValue ts i := by
      simp only [DeclaredValue,record,not_false_eq_true,true_and,Bool.and_eq_true,Bool.or_eq_true,
        beq_iff_eq,valueTypeHead_iff,Bool.not_eq_true',←Bool.not_eq_true,reserved_iff,and_comm]
    by_cases value : DeclaredValue ts i
    · rw [if_pos (test.mpr value)]
      simp [record,value,Std.HashSet.contains_insert,or_comm]
    · rw [if_neg (mt test.mp value)]
      simp [record,value]

private theorem labels (index : Indexed ts heads) (set : DataNames → Std.HashSet String) (kind : Nat → Prop)
    (each : ∀ seen i, (set (addDataName ts (hasValueTypes ts) seen i)).contains name ↔
      (set seen).contains name ∨ kind i ∧ spelling ts (keywordAt ts i+1) = name)
    (empty : set {} = {}) :
    (set (heads.foldl (addDataName ts (hasValueTypes ts)) {})).contains name ↔ Label ts kind name := by
  have all (xs : List Nat) (seen : DataNames) :
      (set (xs.foldl (addDataName ts (hasValueTypes ts)) seen)).contains name ↔
        (set seen).contains name ∨ ∃ i ∈ xs, kind i ∧ spelling ts (keywordAt ts i+1) = name := by
    induction xs generalizing seen with
    | nil => simp
    | cons i xs ih => rw [List.foldl_cons,ih,each]; simp [or_assoc]
  rw [←Array.foldl_toList,all]
  simp [Label,empty,index _]

theorem recordNames_iff (index : Indexed ts heads) (name : String) :
    (heads.foldl (addDataName ts (hasValueTypes ts)) {}).records.contains name ↔ RecordLabel ts name :=
  labels index DataNames.records _ (fun seen i => (added ts i seen name).1) rfl

theorem valueNames_iff (index : Indexed ts heads) (name : String) :
    (heads.foldl (addDataName ts (hasValueTypes ts)) {}).values.contains name ↔ ValueLabel ts name :=
  labels index DataNames.values _ (fun seen i => (added ts i seen name).2) rfl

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

variable {label : String → Prop}

private theorem typeUse_iff {names : Std.HashSet String} (match_ : ∀ n, names.contains n ↔ label n) :
    typeUse ts names (Thunk.mk fun _ => knownTags? ts) site i depth ↔
      TypeOrConstructor ts site i depth ∧ label (spelling ts i) := by
  simp only [typeUse,←spelling_bang,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    bne_iff_ne,beq_iff_eq,Thunk.get,knownTags_iff,match_]
  cases site <;>
    simp [TypeOrConstructor,PlainCall,inferredBinding,←spelling_bang,and_assoc,or_assoc] <;>
    simp only [and_comm,and_left_comm,and_assoc]

private def Emits (present : α → Prop) (hit : Prop) : ForInStep α → Prop
  | .done out => present out ∧ hit
  | .yield out => present out ↔ hit

private theorem visit_iff (ts : Array Token) (names : Std.HashSet String) (match_ : ∀ n, names.contains n ↔ label n)
    (step : String → α → ForInStep α) (present : α → Prop) (wanted : String → Prop)
    (emit : ∀ n s, Emits present (present s ∨ wanted n) (step n s)) (state : α) (site : TypeSite) (i depth : Nat) :
    present (visitTypes ts names (Thunk.mk fun _ => knownTags? ts) site step state i depth) ↔
      present state ∨ TypeUse ts (fun n => label n ∧ wanted n) site i depth := by
  rw [visitTypes,use_step]
  split
  · rename_i live
    rw [←spelling_at (ts := ts) (i := i) (by omega)]
    simp only [live,true_and]
    let t := spelling ts i
    let test := typeUse ts names (Thunk.mk fun _ => knownTags? ts) site i depth
    let here := TypeOrConstructor ts site i depth ∧ label t ∧ wanted t
    let action := if test then step t state else .yield state
    have progress : Emits present (present state ∨ here) action := by
      have ok : test ↔ TypeOrConstructor ts site i depth ∧ label t := typeUse_iff match_
      unfold action here
      by_cases found : test
      · simpa [found,(ok.mp found).1,(ok.mp found).2] using emit t state
      · simp [found,←and_assoc,mt ok.mpr found,Emits]
    have next : (if t == "{" || t == "(" then depth+1
        else if t == "}" || t == ")" then depth-1 else depth) = nextDepth t depth := by simp [nextDepth]
    rw [next]
    change present (match (generalizing := false) action with
      | .done result => result
      | .yield state => if nextDepth t depth == 0 && (t == ";" || t == "}") then state
          else visitTypes ts names (Thunk.mk fun _ => knownTags? ts) site step state (i+1) (nextDepth t depth)) ↔
      present state ∨ here ∨ ((nextDepth t depth = 0 → t ∉ [";","}"]) ∧ _)
    cases eq : action with
    | done out =>
      rw [eq] at progress
      exact ⟨fun _ => progress.2.imp_right Or.inl,fun _ => progress.1⟩
    | yield out =>
      rw [eq] at progress
      dsimp only [Emits] at progress
      dsimp only
      by_cases stop : nextDepth t depth == 0 && (t == ";" || t == "}")
      · rw [if_pos stop,progress]
        have closed : ¬(nextDepth t depth = 0 → t ∉ [";","}"]) := by
          have hit : nextDepth t depth = 0 ∧ t ∈ [";","}"] := by simpa using stop
          exact fun ok => ok hit.1 hit.2
        rw [iff_false_intro closed]
        simp only [false_and,or_false]
      · rw [if_neg stop,visit_iff ts names match_ step present wanted emit out,progress]
        have more : nextDepth t depth = 0 → t ∉ [";","}"] := by simpa using stop
        rw [iff_true_intro more]
        simp only [true_and,or_assoc,t]
  · simp [*]
termination_by ts.size - i

theorem usesType_iff (ts : Array Token) (names : Std.HashSet String) (match_ : ∀ n, names.contains n ↔ label n)
    (site : TypeSite) (i depth : Nat) :
    usesType ts names (Thunk.mk fun _ => knownTags? ts) site i depth ↔ TypeUse ts label site i depth := by
  simpa [usesType] using visit_iff ts names match_ (fun _ _ => .done true) (· = true) (fun _ => True)
    (by simp [Emits]) false site i depth

theorem namesUsed_iff (ts : Array Token) (names : Std.HashSet String) (match_ : ∀ n, names.contains n ↔ label n)
    (site : TypeSite) (i depth : Nat) (n : String) :
    n ∈ visitTypes ts names (Thunk.mk fun _ => knownTags? ts) site (fun t xs => .yield (t::xs)) [] i depth ↔
      TypeUse ts (fun t => label t ∧ t = n) site i depth := by
  simpa using visit_iff ts names match_ (fun t xs => .yield (t::xs)) (n ∈ ·) (· = n)
    (by simp [Emits,or_comm,eq_comm]) [] site i depth

end ViveProofs.Grammar.Lexer
