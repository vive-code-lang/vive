-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented
import ViveProofs.Grammar.Lexer.Scanning

/-! Rows containing no quote or possible comment opener can count parentheses
    by scalar. Every such delimiter is a complete punctuation token. -/
namespace ViveProofs.Grammar.Lexer.Parentheses
open Vive.Source.Rows (countPlain)
open Vive.Surface.Frame.Logical.Rows (depthAfter)
open Lexical (SignedDigits Exponent FloatTail)

private def bracket (c : Char) := c = '(' ∨ c = ')'

private theorem digit (h : Digit pre c) (p : bracket m) : m ≠ c := by
  rintro rfl
  rcases p with rfl|rfl <;> rcases pre with _|(_|_) <;> contradiction

private theorem digits (h : Digits pre cs) (p : bracket m) : m ∉ cs := by
  have tail {xs} (t : DigitTail pre xs) : m ∉ xs := by
    induction t with
    | nil => simp
    | digit d _ ih => simp [digit d p,ih]
    | separated d _ ih =>
      have : m ≠ '_' := by rcases p with rfl|rfl <;> decide
      simp [digit d p,ih,this]
  cases cs with
  | nil => simp
  | cons c cs => simp [digit h.1 p,tail h.2]

private theorem exponent (e : Exponent cs) (p : bracket m) : m ∉ cs := by
  obtain ⟨c,ds,rfl,kind,n⟩ := e
  have ne : m ≠ c := by rcases p with rfl|rfl <;> rcases kind with rfl|rfl <;> decide
  cases n with
  | plain d => simp [ne,digits d p]
  | @signed sign _ allowed d =>
    have : m ≠ sign := by rcases p with rfl|rfl <;> rcases allowed with rfl|rfl <;> decide
    simp [this,ne,digits d p]

private theorem numeric (tag : Numeric xs) (p : bracket m) : m ∉ xs := by
  cases tag with
  | integer n =>
    cases n with
    | decimal d => exact digits d p
    | prefixed pre d =>
      have : m ≠ '0' ∧ m ≠ marker pre := by rcases p with rfl|rfl <;> cases pre <;> decide
      simp [this.1,this.2,digits d p]
  | float f =>
    obtain ⟨ds,tail,eq,d,body⟩ := f
    change xs = ds ++ tail at eq
    have no : m ∉ tail := by
      cases body with
      | power e => exact exponent e p
      | @point ds rest d e =>
        have dot : m ≠ '.' := by rcases p with rfl|rfl <;> decide
        rcases e with rfl|e
        · simp [dot,digits d p]
        · simp [dot,digits d p,exponent e p]
    simp [eq,digits d p,no]

private theorem blocked (xs : List Char) : xs.foldl countPlain none = none := by
  induction xs <;> simp [countPlain, *]

private theorem absent (no : ∀ m, bracket m → m ∉ xs) (ready : xs.foldl countPlain (some d) = some n) :
    depthAfter (String.mk xs) d = n := by
  have same : d = n := by
    induction xs with
    | nil => simpa using ready
    | cons c cs ih =>
      have l : c ≠ '(' := fun eq => no _ (.inl rfl) (by simp [eq])
      have r : c ≠ ')' := fun eq => no _ (.inr rfl) (by simp [eq])
      simp only [List.foldl_cons,countPlain,beq_iff_eq,l,r,if_false] at ready
      split at ready
      · simp [blocked] at ready
      · exact ih (fun m p inside => no _ p (.tail _ inside)) ready
  have ne {c} (hp : bracket c) : String.mk xs ≠ String.mk [c] := by
    intro eq; cases eq; exact no c hp (by simp)
  have l : String.mk xs ≠ "(" := ne (.inl rfl)
  have r : String.mk xs ≠ ")" := ne (.inr rfl)
  simp [depthAfter,l,r,same]

private theorem token (tag : Lexeme xs) (ready : xs.foldl countPlain (some d) = some n) :
    depthAfter (String.mk xs) d = n := by
  cases tag with
  | binary _ => simp [countPlain,blocked] at ready
  | quoted q _ => rcases q with rfl|rfl <;> simp [countPlain,blocked] at ready
  | name name =>
    apply absent _ ready
    intro m par
    apply Lexical.Name.excludes name
    rcases par with rfl|rfl <;> unfold Lexical.Subsequent Lexical.Initial <;> decide
  | number num => exact absent (fun _ => numeric num) ready
  | punctuation p =>
    cases p with
    | @one c _ =>
      by_cases par : bracket c
      · rcases par with rfl|rfl <;> simpa [countPlain,depthAfter] using ready
      · apply absent _ ready
        intro m h; simp only [List.mem_singleton]; rintro rfl; exact par h
    | two hit =>
      apply absent _ ready
      have all : ∀ pair ∈ doubles, '(' ∉ [pair.1,pair.2] ∧ ')' ∉ [pair.1,pair.2] := by decide +kernel
      rintro _ (rfl|rfl)
      · exact (all _ hit).1
      · exact (all _ hit).2
    | three e => apply absent _ ready; rcases e with rfl|rfl <;> rintro _ (rfl|rfl) <;> decide
    | inclusive => apply absent _ ready; rintro _ (rfl|rfl) <;> decide

private theorem normal (ready : (c::cs).foldl countPlain (some d) = some n) :
    select c cs = .token ∨ (select c cs = .space ∧ ¬bracket c) := by
  have unquoted : ¬Quote c := by rintro (rfl|rfl) <;> simp [countPlain,blocked] at ready
  have note : c ≠ '#' ∧ c ≠ '/' := by constructor <;> rintro rfl <;> simp [countPlain,blocked] at ready
  have binary : ¬(c = 'b' ∧ cs.head? = some '"') := by
    rintro ⟨rfl,head⟩
    cases cs with
    | nil => cases head
    | cons x xs => cases head; simp [countPlain,blocked] at ready
  unfold select
  split
  · rename_i lf; subst c; right; exact ⟨rfl,by unfold bracket; decide⟩
  split
  · rename_i ws; right; refine ⟨rfl,?_⟩
    rcases ws with rfl|rfl|rfl <;> unfold bracket <;> decide
  simp [note.1,note.2,unquoted,binary]

theorem projection (scan : Scan path site src result) (ok : result = .ok ts)
    (ready : src.foldl countPlain (some d) = some n) :
    ts.foldl (fun z t => depthAfter t.text z) d = n := by
  induction scan generalizing ts d with
  | eof => cases ok; cases ready; simp [depthAfter,Vive.Surface.Site.token]
  | reject _ => cases ok
  | @consume c cs piece rest site result best live tail ih =>
    cases result with
    | error e => cases ok
    | ok after =>
      cases ok
      have category := normal ready
      rw [best.split,List.foldl_append] at ready
      cases first : piece.foldl countPlain (some d) with
      | none => simp [first,blocked] at ready
      | some k =>
        rw [first] at ready
        have valid := best.valid
        have step : ((select c cs).keep site piece).foldl (fun z t => depthAfter t.text z) d = k := by
          rcases category with visible | ⟨silent,unmarked⟩
          · rw [visible] at valid ⊢
            exact token valid first
          · rw [silent] at valid ⊢
            change piece = [c] at valid
            rw [valid] at first
            have l : c ≠ '(' := fun eq => unmarked (.inl eq)
            have r : c ≠ ')' := fun eq => unmarked (.inr eq)
            simp only [List.foldl_cons,List.foldl_nil,countPlain,beq_iff_eq,l,r,if_false] at first
            split at first
            · cases first
            · exact Option.some.inj first
        rw [List.foldl_append,step]
        exact ih rfl ready

end ViveProofs.Grammar.Lexer.Parentheses
