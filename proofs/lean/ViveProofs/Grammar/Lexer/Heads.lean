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

def depthAt (ts : Array Token) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let prev := depthAt ts i
    if spelling ts i == "{" then prev+1 else if spelling ts i == "}" then prev-1 else prev

def boundary (ts : Array Token) : Nat → Bool
  | 0 => false
  | i+1 => depthAt ts (i+1) == 0 && (spelling ts i == ";" || spelling ts i == "}")

def ValueUse (ts : Array Token) (i : Nat) :=
  let j := keywordAt ts i
  let head := spelling ts j
  let after := spelling ts (j+1)
  (after = "(" ∧ Vive.Surface.validName head ∧ TypeUse ts (RecordLabel ts) .function (j+1) 0) ∨
    (head = "sum" ∧ Vive.Surface.validName after ∧ TypeUse ts (RecordLabel ts) .payload (j+2) 0) ∨
    (head = "record" ∧
      ((RecordLabel ts after ∧ TypeUse ts (ValueLabel ts) .field (j+2) 0) ∨
        (¬RecordLabel ts after ∧ TypeUse ts (RecordLabel ts) .field (j+2) 0)))

def ValueRecords (ts : Array Token) :=
  ∃ i, i+1 < ts.size ∧ boundary ts i ∧ ValueUse ts i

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

private theorem walk_iff (ts : Array Token) (test : Nat → Bool) (candidate : Nat → Prop)
    (spec : ∀ i, i+1 < ts.size → (test i ↔ candidate i)) (i : Nat) :
    hasDeclarationHead.walk ts test i (depthAt ts i) (boundary ts i) ↔
      ∃ j, i ≤ j ∧ j+1 < ts.size ∧ boundary ts j ∧ candidate j := by
  rw [hasDeclarationHead.walk]
  split
  next inside =>
    have token := spelling_at (ts := ts) (i := i) (by omega)
    rw [←token]
    have hit : (boundary ts i && test i) = true ↔ boundary ts i ∧ candidate i := by
      rw [Bool.and_eq_true, spec i inside]
    split
    next found =>
      exact ⟨fun _ => ⟨i,Nat.le_refl i,inside,hit.mp found⟩,fun _ => rfl⟩
    next future =>
      change hasDeclarationHead.walk ts test (i+1) (depthAt ts (i+1)) (boundary ts (i+1)) = true ↔ _
      rw [walk_iff ts test candidate spec (i+1)]
      constructor
      · rintro ⟨j,later,rest⟩; exact ⟨j,by omega,rest⟩
      · rintro ⟨j,after,bound,valid⟩
        have ne : i ≠ j := fun e => future (hit.mpr (e.symm ▸ valid))
        exact ⟨j,by omega,bound,valid⟩
  next outside =>
    constructor
    · intro h; cases h
    · rintro ⟨j,ge,live,_⟩; omega
termination_by ts.size - i

private theorem hasDeclarationHead_iff (test : Nat → Bool) (candidate : Nat → Prop)
    (spec : ∀ i, i+1 < ts.size → (test i ↔ candidate i)) :
    hasDeclarationHead ts test ↔ ∃ i, i+1 < ts.size ∧ boundary ts i ∧ candidate i := by
  simpa [hasDeclarationHead,depthAt,boundary] using walk_iff ts test candidate spec 0

theorem hasValueRecord_iff : hasValueRecord ts ↔ ValueRecords ts := by
  unfold hasValueRecord ValueRecords
  apply hasDeclarationHead_iff
  intro i _
  have records := usesType_iff ts _ (recordNames_iff (ts := ts))
  have values := usesType_iff ts _ (valueNames_iff (ts := ts))
  let names := Vive.Surface.Frame.dataNames ts (hasValueTypes ts)
  have field (n : String) (j : Nat) :
      Vive.Surface.Frame.usesType ts (if names.records.contains n then names.values else names.records)
        (Thunk.mk fun _ => Vive.Surface.Frame.knownTags? ts) .field j 0 ↔
      (RecordLabel ts n ∧ TypeUse ts (ValueLabel ts) .field j 0) ∨
        (¬RecordLabel ts n ∧ TypeUse ts (RecordLabel ts) .field j 0) := by
    split
    · rename_i h; simp [names,values,(recordNames_iff n).mp h]
    · rename_i h; simp [names,records,mt (recordNames_iff n).mpr h]
  unfold names at field
  simp only [Thunk.get,Vive.Surface.startsSum,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,records,field]
  simp [ValueUse,head_eq,←spelling_bang,spelling,and_assoc,or_assoc]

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

def ValueTypeHead (ts : Array Token) (i : Nat) :=
  let j := keywordAt ts i
  spelling ts j = "domain" ∨ spelling ts j = "sum" ∧ Vive.Surface.validName (spelling ts (j+1))

theorem hasValueTypes_iff : hasValueTypes ts ↔ ∃ i, i+1 < ts.size ∧ boundary ts i ∧ ValueTypeHead ts i := by
  unfold hasValueTypes
  apply hasDeclarationHead_iff
  intro i _
  simp [ValueTypeHead,head_eq,←spelling_bang,Vive.Surface.startsSum,spelling]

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
