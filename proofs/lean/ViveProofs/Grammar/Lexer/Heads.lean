-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Module

/-! Mixed lexical fallback is selected by a top-level declaration head.
A semicolon or closing brace at depth zero establishes a boundary.
After optional visibility, a physical proc head differs from a value
function named proc by its following token. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token)
open Vive.Surface.Frame (hasPlaceHead placeDeclaration placeHead headPosition)

def spelling (ts : Array Token) (i : Nat) := (ts[i]?.map (·.text)).getD ""

def depthAt (ts : Array Token) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let prev := depthAt ts i
    if spelling ts i == "{" then prev+1 else if spelling ts i == "}" then prev-1 else prev

def boundary (ts : Array Token) : Nat → Bool
  | 0 => false
  | i+1 => depthAt ts (i+1) == 0 && (spelling ts i == ";" || spelling ts i == "}")

def keywordAt (ts : Array Token) (i : Nat) := if spelling ts i == "pub" then i+1 else i

def PhysicalProc (ts : Array Token) (i : Nat) :=
  spelling ts (keywordAt ts i) = "proc" ∧ spelling ts (keywordAt ts i + 1) ≠ "("

def Candidate (ts : Array Token) (places : Bool) (i : Nat) :=
  if places then placeDeclaration ts i = true else PhysicalProc ts i

def Fallback (ts : Array Token) (places : Bool) :=
  ∃ i, i + 1 < ts.size ∧ boundary ts i ∧ Candidate ts places i

private theorem spell_at {ts : Array Token} (h : i < ts.size) : spelling ts i = ts[i].text := by simp [spelling,h]

private theorem keyword_eq {ts : Array Token} (h : i < ts.size) : keywordAt ts i = headPosition ts i := by
  simp [keywordAt,headPosition,spelling,h,getElem!_pos ts i h]

private theorem keyword_bound {ts : Array Token} (h : i+1 < ts.size) : headPosition ts i < ts.size := by
  unfold headPosition
  split <;> omega

theorem proc_iff {ts : Array Token} (h : i+1 < ts.size) : placeHead ts i scalar false ↔ PhysicalProc ts i := by
  unfold PhysicalProc
  rw [keyword_eq (by omega)]
  have bound := keyword_bound h
  by_cases proc : ts[headPosition ts i].text = "proc" <;>
    simp [placeHead,Id.run,bound,getElem!_pos ts (headPosition ts i) bound,proc,spelling]

private theorem candidate_iff {ts : Array Token} (h : i+1 < ts.size) : placeHead ts i true p ↔ Candidate ts p i := by
  cases p
  · exact proc_iff h
  · rfl

private theorem walk_iff (ts : Array Token) (p : Bool) (i : Nat) :
    hasPlaceHead.walk ts p i (depthAt ts i) (boundary ts i) ↔
      ∃ j, i ≤ j ∧ j+1 < ts.size ∧ boundary ts j ∧ Candidate ts p j := by
  rw [hasPlaceHead.walk]
  split
  next inside =>
    have token := spell_at (ts := ts) (i := i) (by omega)
    rw [←token]
    have test : (boundary ts i && placeHead ts i true p) = true ↔ boundary ts i ∧ Candidate ts p i := by
      rw [Bool.and_eq_true, candidate_iff inside]
    split
    next found =>
      exact ⟨fun _ => ⟨i,Nat.le_refl i,inside,test.mp found⟩,fun _ => rfl⟩
    next future =>
      change hasPlaceHead.walk ts p (i+1) (depthAt ts (i+1)) (boundary ts (i+1)) = true ↔ _
      rw [walk_iff ts p (i+1)]
      constructor
      · rintro ⟨j,later,rest⟩; exact ⟨j,by omega,rest⟩
      · rintro ⟨j,after,bound,valid⟩
        have ne : i ≠ j := fun e => future (test.mpr (e.symm ▸ valid))
        exact ⟨j,by omega,bound,valid⟩
  next outside =>
    constructor
    · intro h; cases h
    · rintro ⟨j,ge,live,_⟩; omega
termination_by ts.size - i

theorem hasPlaceHead_iff : hasPlaceHead ts places ↔ Fallback ts places := by
  simpa [Fallback,hasPlaceHead,depthAt,boundary] using walk_iff ts places 0

theorem PhysicalProc.typed (proc : PhysicalProc ts i) (h : i+1 < ts.size) : placeDeclaration ts i := by
  obtain ⟨kw,next⟩ := proc
  rw [keyword_eq (by omega)] at kw next
  have bound := keyword_bound h
  rw [spell_at bound] at kw
  simpa [placeDeclaration,placeHead,Id.run,bound,getElem!_pos ts (headPosition ts i) bound,kw,spelling] using next

theorem Fallback.typed (fallback : Fallback ts p) : Vive.Surface.Frame.typedHeads ts := by
  apply hasPlaceHead_iff.mpr
  obtain ⟨i,bound,start,ok⟩ := fallback
  refine ⟨i,bound,start,?_⟩
  cases p
  · exact PhysicalProc.typed ok bound
  · exact ok

end ViveProofs.Grammar.Lexer
