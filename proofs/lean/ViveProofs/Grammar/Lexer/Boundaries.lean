-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Place

/-! A declaration starts after a semicolon or closing brace at
    depth zero. Both the early search and the record index see
    exactly these positions. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Token)
open Vive.Surface.Frame (visitHeads hasDeclarationHead valueTypeHead hasValueTypes indexHeads valueHeads)

def depthAt (ts : Array Token) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let prev := depthAt ts i
    if spelling ts i == "{" then prev+1 else if spelling ts i == "}" then prev-1 else prev

def boundary (ts : Array Token) : Nat → Bool
  | 0 => false
  | i+1 => depthAt ts (i+1) == 0 && (spelling ts i == ";" || spelling ts i == "}")

theorem suffix_step (size i : Nat) (hit : Nat → Prop) :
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

def Head (ts : Array Token) (i : Nat) := i+1 < ts.size ∧ boundary ts i

private def Later (ts : Array Token) (test : Nat → Prop) (i : Nat) :=
  ∃ j, i ≤ j ∧ j+1 < ts.size ∧ boundary ts j ∧ test j

private theorem later_step (ts : Array Token) (test : Nat → Prop) (i : Nat) :
    Later ts test i ↔ i+1 < ts.size ∧ ((boundary ts i ∧ test i) ∨ Later ts test (i+1)) :=
  suffix_step ts.size i _

private theorem seek (ts : Array Token) (test : Nat → Bool) (candidate : Nat → Prop)
    (spec : ∀ i, i+1 < ts.size → (test i ↔ candidate i)) (i : Nat) :
    visitHeads ts (fun j _ => if test j then .done true else .yield false) false i (depthAt ts i) (boundary ts i) ↔
      Later ts candidate i := by
  rw [visitHeads,later_step]
  split
  · rename_i live
    rw [←spelling_at (ts := ts) (i := i) (by omega)]
    by_cases here : boundary ts i
    · by_cases yes : candidate i
      · simp only [live,here,yes,(spec i live).mpr yes,↓reduceIte,true_and,true_or]
      · simp only [live,here,yes,mt (spec i live).mp yes,↓reduceIte,true_and,false_or]
        exact seek ts test candidate spec (i+1)
    · simp only [live,here,Bool.false_eq_true,↓reduceIte,true_and,false_and,false_or]
      exact seek ts test candidate spec (i+1)
  · simp [*]
termination_by ts.size - i

theorem hasDeclarationHead_iff (test : Nat → Bool) (candidate : Nat → Prop)
    (spec : ∀ i, i+1 < ts.size → (test i ↔ candidate i)) :
    hasDeclarationHead ts test ↔ ∃ i, i+1 < ts.size ∧ boundary ts i ∧ candidate i := by
  simpa [hasDeclarationHead,depthAt,boundary,Later] using seek ts test candidate spec 0

def ValueTypeHead (ts : Array Token) (i : Nat) :=
  let j := keywordAt ts i
  spelling ts j = "domain" ∨ spelling ts j = "sum" ∧ Vive.Surface.validName (spelling ts (j+1))

theorem valueTypeHead_iff : valueTypeHead ts i ↔ ValueTypeHead ts i := by
  simp [valueTypeHead,ValueTypeHead,head_eq,←spelling_bang,Vive.Surface.startsSum,spelling]

theorem hasValueTypes_iff : hasValueTypes ts ↔ ∃ i, i+1 < ts.size ∧ boundary ts i ∧ ValueTypeHead ts i :=
  hasDeclarationHead_iff _ _ fun _ _ => valueTypeHead_iff

def PlaceOnly (ts : Array Token) (i : Nat) :=
  spelling ts (keywordAt ts i) ≠ "record" ∧ Place ts i

def ValueModule (ts : Array Token) := ¬∃ i, Head ts i ∧ PlaceOnly ts i

private theorem place_only (ts : Array Token) (i : Nat) :
    (ts[Vive.Surface.Frame.headPosition ts i]!.text != "record" && Vive.Surface.Frame.placeDeclaration ts i) ↔ PlaceOnly ts i := by
  simp only [PlaceOnly,Vive.Surface.Frame.placeDeclaration,head_eq,←spelling_bang,
    Bool.and_eq_true,bne_iff_ne,placeHead_iff ts i true reserved_iff]

private theorem positions (ts : Array Token) (blocked : Nat → Bool) (out : Array Nat) (j i : Nat) :
    j ∈ visitHeads ts (fun k xs => if blocked k then .done #[] else .yield (xs.push k))
        out i (depthAt ts i) (boundary ts i) ↔
      ¬Later ts (fun k => blocked k) i ∧ (j ∈ out ∨ Later ts (· = j) i) := by
  rw [visitHeads,later_step ts (fun k => blocked k) i, later_step ts (· = j) i]
  split
  · rename_i live
    rw [←spelling_at (ts := ts) (i := i) (by omega)]
    by_cases head : boundary ts i
    · simp only [live,head,↓reduceIte,true_and]
      by_cases block : blocked i
      · simp [block]
      · simp only [block,Bool.false_eq_true,↓reduceIte,false_or]
        change j ∈ visitHeads ts _ (out.push i) (i+1) (depthAt ts (i+1)) (boundary ts (i+1)) ↔ _
        rw [positions ts blocked (out.push i) j (i+1)]
        simp [or_assoc,eq_comm (b := j)]
    · simp only [live,head,Bool.false_eq_true,↓reduceIte,true_and,false_and,false_or]
      exact positions ts blocked out j (i+1)
  · simp [*]
termination_by ts.size - i

private theorem indexHeads_iff : i ∈ indexHeads ts blocked ↔
    (¬∃ j, Head ts j ∧ blocked j) ∧ Head ts i := by
  simpa [indexHeads,depthAt,boundary,Head,Later,and_assoc] using positions ts blocked #[] i 0

theorem valueHeads_iff : i ∈ valueHeads ts ↔ ValueModule ts ∧ Head ts i := by
  simp only [valueHeads,indexHeads_iff,place_only,ValueModule]

def Indexed (ts : Array Token) (heads : Array Nat) := ∀ i, i ∈ heads ↔ Head ts i

theorem indexHeads_exact (ts : Array Token) : Indexed ts (indexHeads ts) := by
  intro i
  simp [indexHeads_iff]

theorem valueIndex (ordinary : ValueModule ts) : Indexed ts (valueHeads ts) := by
  intro i
  simp only [valueHeads_iff,ordinary,true_and]

theorem Indexed.types (index : Indexed ts heads) :
    heads.any (valueTypeHead ts) = hasValueTypes ts := by
  rw [Bool.eq_iff_iff]
  simp only [Array.any_eq_true',index _,valueTypeHead_iff,hasValueTypes_iff,Head,and_assoc]

end ViveProofs.Grammar.Lexer
