-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Place
import ViveProofs.Grammar.Lexer.Records
import ViveProofs.Surface.Intrinsic

/-! Mixed lexical fallback is selected by a top-level declaration head.
A semicolon or closing brace at depth zero establishes a boundary.
After optional visibility, a physical proc head differs from a value
function named proc by its following token. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token)
open Vive.Surface.Frame (hasDeclarationHead hasPlaceHead hasValueRecord hasValueTypes placeDeclaration placeHead headPosition)

def ValueUse (ts : Array Token) (i : Nat) (wanted : String → Prop := fun _ => True) :=
  let j := keywordAt ts i
  let head := spelling ts j
  let after := spelling ts (j+1)
  let target := fun name => RecordLabel ts name ∧ wanted name
  if after = "(" ∧ Vive.Surface.validName head then TypeUse ts target .function (j+1) 0
  else if head = "sum" ∧ Vive.Surface.validName after then TypeUse ts target .payload (j+2) 0
  else head = "record" ∧ hasValueTypes ts ∧
    ((RecordLabel ts after ∧ wanted after ∧ TypeUse ts (ValueLabel ts) .field (j+2) 0) ∨
      (¬RecordLabel ts after ∧ TypeUse ts target .field (j+2) 0))

def ValueRecords (ts : Array Token) :=
  ValueModule ts ∧ ∃ i, Head ts i ∧ ValueUse ts i

def RecordType (ts : Array Token) (n : String) :=
  CoreType n ∧ (n ∉ ["bool","Bool","word"] ++ Surface.Intrinsic.widths ∨ ¬ValueRecords ts)

def Candidate (ts : Array Token) (places : Bool) (i : Nat) :=
  if places then Place ts i true (RecordType ts) else PhysicalProc ts i

def Fallback (ts : Array Token) (places : Bool) :=
  ∃ i, i + 1 < ts.size ∧ boundary ts i ∧ Candidate ts places i

private theorem keyword_eq {ts : Array Token} (h : i < ts.size) : keywordAt ts i = headPosition ts i := by
  simp [keywordAt,headPosition,spelling,h,getElem!_pos ts i h]

private theorem keyword_bound {ts : Array Token} (h : i+1 < ts.size) : headPosition ts i < ts.size := by
  unfold headPosition
  split <;> omega

theorem proc_iff {ts : Array Token} (h : i+1 < ts.size) : placeHead ts i scalar false check ↔ PhysicalProc ts i := by
  unfold PhysicalProc
  rw [keyword_eq (by omega)]
  have bound := keyword_bound h
  by_cases proc : ts[headPosition ts i].text = "proc" <;>
    simp [placeHead,Id.run,bound,getElem!_pos ts (headPosition ts i) bound,proc,spelling]

private theorem candidate_iff {ts : Array Token} {check : String → Bool}
    (field : ∀ n, check n ↔ RecordType ts n) (h : i+1 < ts.size) :
    placeHead ts i true p check ↔ Candidate ts p i := by
  cases p
  · exact proc_iff h
  · exact placeHead_iff ts i true field

open Vive.Surface.Frame (RecordQuery recordQuery? addDataName knownTags? usesType)

def QueryUse (ts : Array Token) (wanted : String → Prop) (q : RecordQuery) :=
  match q.owner? with
  | none => TypeUse ts (fun n => q.names.contains n ∧ wanted n) q.site q.first 0
  | some owner => wanted owner ∧ TypeUse ts (fun n => q.names.contains n) q.site q.first 0

theorem query_iff (index : Indexed ts heads) (i : Nat) (wanted : String → Prop) :
    (∃ q, recordQuery? ts (hasValueTypes ts)
      (Thunk.mk fun _ => heads.foldl (addDataName ts (hasValueTypes ts)) {}) i = some q ∧
          QueryUse ts wanted q) ↔ ValueUse ts i wanted := by
  have look (j) : (ts[j]?.map (·.text)).getD "" = spelling ts j := rfl
  simp only [recordQuery?,Thunk.get,ValueUse,head_eq,←spelling_bang,look,Vive.Surface.startsSum,
    Bool.and_eq_true,beq_iff_eq]
  split
  · simp [QueryUse,recordNames_iff index]
  split
  · simp [QueryUse,recordNames_iff index]
  split
  · rename_i eligible
    split
    · rename_i hit
      have record := (recordNames_iff index _).mp hit
      have matched := valueNames_iff index
      rw [eligible.2] at matched
      simp [eligible.1,eligible.2,record,QueryUse,matched]
    · rename_i miss
      have record := mt (recordNames_iff index _).mpr miss
      have matched := recordNames_iff index
      rw [eligible.2] at matched
      simp [eligible.1,eligible.2,record,QueryUse,matched]
  · rename_i miss
    simp [←and_assoc,miss]

private theorem query_any (ts : Array Token) (query : Option RecordQuery) :
    query.any (fun q => usesType ts q.names (Thunk.mk fun _ => knownTags? ts) q.site q.first 0) ↔
      ∃ q, query = some q ∧ QueryUse ts (fun _ => True) q := by
  cases query with
  | none => simp
  | some q =>
    have match_ := usesType_iff ts q.names (label := fun n => q.names.contains n) (fun _ => Iff.rfl)
    cases owner : q.owner? <;> simp [match_,QueryUse,owner]

theorem hasValueRecord_iff : hasValueRecord ts ↔ ValueRecords ts := by
  unfold hasValueRecord ValueRecords
  by_cases ordinary : ValueModule ts
  case neg => simp only [Array.any_eq_true',valueHeads_iff,ordinary,false_and,exists_false]
  have index := valueIndex ordinary
  simp only [index.types,Array.any_eq_true',valueHeads_iff,ordinary,true_and,query_any,query_iff index]

theorem hasPlaceHead_iff : hasPlaceHead ts places ↔ Fallback ts places := by
  unfold hasPlaceHead Fallback
  apply hasDeclarationHead_iff
  intro i h
  apply candidate_iff _ h
  intro n
  change (Vive.Core.reservedTypeName n &&
    (!(Vive.Surface.Intrinsic.boolean n || (Vive.Surface.Intrinsic.integer? n).isSome) || !hasValueRecord ts)) = true ↔ _
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    reserved_iff,Vive.Surface.Intrinsic.boolean,beq_iff_eq,Surface.Intrinsic.integer_name,hasValueRecord_iff]
  simp [RecordType,or_assoc,or_comm,or_left_comm]

theorem PhysicalProc.typed (proc : PhysicalProc ts i) (h : i+1 < ts.size) : placeDeclaration ts i := by
  obtain ⟨kw,next⟩ := proc
  rw [keyword_eq (by omega)] at kw next
  have bound := keyword_bound h
  rw [spelling_at bound] at kw
  simpa [placeDeclaration,placeHead,Id.run,bound,getElem!_pos ts (headPosition ts i) bound,kw,spelling] using next

theorem Fallback.typed (fallback : Fallback ts p) : Vive.Surface.Frame.typedHeads ts := by
  apply hasPlaceHead_iff.mpr
  obtain ⟨i,bound,start,ok⟩ := fallback
  refine ⟨i,bound,start,?_⟩
  cases p
  · exact .inl ok
  · exact ok

end ViveProofs.Grammar.Lexer
