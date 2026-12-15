-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented
import ViveProofs.Grammar.Lexer.Scanning
import ViveProofs.Text.Window

/-! ASCII rows containing no quote or possible comment opener can count
    parentheses and static list brackets by byte. Each delimiter is a complete punctuation token. -/
namespace ViveProofs.Grammar.Lexer.Parentheses
open Vive.Source.Rows (plainDepth groupDepth)
open Vive.Surface.Lexer (ascii byteAt)
open Text (Suffix width window)
open Vive.Surface.Frame.Logical.Rows (singleByte depthAfter depthBefore)
open Lexical (SignedDigits Exponent FloatTail)

theorem singleByte_eq (s : String) (small : Ascii c) (nz : c.toNat ≠ 0) :
    singleByte s = ascii c ↔ s = String.mk [c] := by
  have zero : (0 : UInt8) ≠ ascii c := by
    intro e
    apply nz
    rw [←small.value,←e]
    rfl
  have first : singleByte s = ascii c ↔ s.utf8ByteSize = 1 ∧ s.toList.head? = some c := by
    rw [←(Suffix.start s).head_eq small nz]
    by_cases one : s.utf8ByteSize = 1
    · simp [singleByte,byteAt,one]
    · simp [singleByte,one,zero]
  rw [first]
  constructor
  · rintro ⟨len,hit⟩
    have size := (Suffix.start s).size
    obtain ⟨xs,words⟩ := List.head?_eq_some_iff.mp hit
    cases xs with
    | nil => exact String.ext words
    | cons x tail =>
      have pos := Text.width_pos (xs:=x::tail) (by simp)
      rw [words,Text.width_cons,small.size] at size
      omega
  · rintro rfl
    exact ⟨by change width [c] = 1; simp [small.size],rfl⟩

theorem depthAfter_eq (word : String) (d : Nat) :
    depthAfter word d = if word == "(" then d+1 else if word == ")" then d-1 else d := by
  simp (disch := decide) only [depthAfter,beq_iff_eq,singleByte_eq]

theorem depthBefore_eq (word : String) (d : Nat) :
    depthBefore word d = if word == ")" then d+1 else if word == "(" then d-1 else d := by
  simp (disch := decide) only [depthBefore,beq_iff_eq,singleByte_eq]

theorem depth_eq (lists : Bool) (s : String) (d : Nat) :
    groupDepth lists d (singleByte s) =
      if lists && s == "[" || s == "(" then d+1
      else if lists && s == "]" || s == ")" then d-1 else d := by
  simp (disch := decide) only [groupDepth,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,singleByte_eq]

def countPlain (lists : Bool) (depth : Option Nat) (c : Char) :=
  if ¬Ascii c || c == '"' || c == '`' || c == '#' || c == '/' then none
  else if lists && c == '[' || c == '(' then depth.map (·+1)
  else if lists && c == ']' || c == ')' then depth.map (·-1)
  else depth

private def bracket (c : Char) := c = '(' ∨ c = ')' ∨ c = '[' ∨ c = ']'

private theorem numeral (h : Numeral cs) (p : bracket m) : m ∉ cs := by
  rcases p with rfl|rfl|rfl|rfl <;> exact h.excludes _ (by decide)

private theorem digits (h : Digits none cs) (p : bracket m) : m ∉ cs := numeral (.decimal h) p

private theorem exponent (e : Exponent cs) (p : bracket m) : m ∉ cs := by
  obtain ⟨c,ds,rfl,kind,n⟩ := e
  have ne : m ≠ c := by rcases p with rfl|rfl|rfl|rfl <;> rcases kind with rfl|rfl <;> decide
  cases n with
  | plain d => simp [ne,digits d p]
  | @signed sign _ allowed d =>
    have : m ≠ sign := by rcases p with rfl|rfl|rfl|rfl <;> rcases allowed with rfl|rfl <;> decide
    simp [this,ne,digits d p]

private theorem numeric (tag : Numeric xs) (p : bracket m) : m ∉ xs := by
  cases tag with
  | integer n => exact numeral n p
  | float f =>
    obtain ⟨ds,tail,eq,d,body⟩ := f
    change xs = ds ++ tail at eq
    have no : m ∉ tail := by
      cases body with
      | power e => exact exponent e p
      | @point ds rest d e =>
        have dot : m ≠ '.' := by rcases p with rfl|rfl|rfl|rfl <;> decide
        rcases e with rfl|e
        · simp [dot,digits d p]
        · simp [dot,digits d p,exponent e p]
    simp [eq,digits d p,no]

private theorem blocked (xs : List Char) : xs.foldl (countPlain lists) none = none := by
  induction xs <;> simp [countPlain, *]

private theorem bytes (h : Suffix s i (xs ++ ys)) (stop : j = i + width xs)
    (e : j ≤ s.utf8ByteSize) : plainDepth.scan s i j d e lists = xs.foldl (countPlain lists) (some d) := by
  unfold plainDepth.scan
  induction xs generalizing i d with
  | nil =>
    simp only [Text.width_nil,Nat.add_zero] at stop
    have last : ¬i < j := by omega
    rw [Vive.Text.walkBytes,dif_neg last]; rfl
  | cons c cs ih =>
    have here : Suffix s i (c :: (cs ++ ys)) := h
    have live : i < j := by have := c.utf8Size_pos; simp only [Text.width_cons] at stop;omega
    rw [Vive.Text.walkBytes,dif_pos live,here.getByte,List.foldl_cons]
    by_cases small : Ascii c
    · have low : ¬ Text.lead c ≥ 128 := by
        change ¬ (Text.lead c).toNat ≥ 128
        rw [small.lead,small.value]
        exact Nat.not_le_of_gt small
      simp (disch := decide) only [groupDepth,countPlain,small,not_true_eq_false,low,decide_false,Bool.false_or,lead_beq]
      have t : Suffix s (i+1) (cs ++ ys) := by simpa [small.size] using here.tail
      have end_ : j = i+1 + width cs := by simpa [small.size,Nat.add_assoc] using stop
      split
      · exact (blocked _).symm
      · split <;> (try split) <;> exact ih t end_
    · have high : Text.lead c ≥ 128 := wide_lead small
      simp [high,countPlain,small,blocked]

theorem plain_window (h : Suffix s i (xs ++ ys)) (lists := false) :
    plainDepth (window s i xs) d lists = xs.foldl (countPlain lists) (some d) := by
  have valid : i + width xs ≤ s.utf8ByteSize := by rw [h.size,Text.width_append]; omega
  simp only [plainDepth,window,Nat.min_eq_left valid]
  cases lists <;> exact bytes h rfl valid

private theorem absent (no : ∀ m, bracket m → m ∉ xs) (ready : xs.foldl (countPlain lists) (some d) = some n) :
    groupDepth lists d (singleByte (String.mk xs)) = n := by
  have same : d = n := by
    induction xs with
    | nil => simpa using ready
    | cons c cs ih =>
      have miss {m} (h : bracket m) : c ≠ m := fun eq => no m h (by simp [eq])
      simp (disch := unfold bracket; decide) only [List.foldl_cons,countPlain,
        Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,miss,and_false,or_false,if_false] at ready
      split at ready
      · simp [blocked] at ready
      · exact ih (fun m p inside => no _ p (.tail _ inside)) ready
  have ne {c} (hp : bracket c) : String.mk xs ≠ String.mk [c] := by
    intro eq; cases eq; exact no c hp (by simp)
  simp (disch := unfold bracket; decide) [depth_eq,ne,same]

private theorem token (tag : Lexeme xs) (ready : xs.foldl (countPlain lists) (some d) = some n) :
    groupDepth lists d (singleByte (String.mk xs)) = n := by
  cases tag with
  | binary body => cases body <;> simp [countPlain,blocked] at ready
  | quoted q _ => rcases q with rfl|rfl <;> simp [countPlain,blocked] at ready
  | name name =>
    apply absent _ ready
    intro m par
    apply Lexical.Name.excludes name
    rcases par with rfl|rfl|rfl|rfl <;> unfold Lexical.Subsequent Lexical.Initial <;> decide
  | number num => exact absent (fun _ => numeric num) ready
  | punctuation p =>
    cases p with
    | @one c _ =>
      by_cases par : bracket c
      · rcases par with rfl|rfl|rfl|rfl <;> cases lists <;> simpa [countPlain,depth_eq,show Ascii '(' by decide,show Ascii ')' by decide,show Ascii '[' by decide,show Ascii ']' by decide] using ready
      · apply absent _ ready
        intro m h; simp only [List.mem_singleton]; rintro rfl; exact par h
    | two hit =>
      apply absent _ ready
      have all : ∀ pair ∈ doubles, ∀ mark ∈ ['(',')','[',']'], mark ∉ [pair.1,pair.2] := by decide +kernel
      intro c ok
      apply all _ hit c
      simpa [bracket] using ok
    | three e => apply absent _ ready; rcases e with rfl|rfl <;> rintro _ (rfl|rfl|rfl|rfl) <;> decide
    | inclusive => apply absent _ ready; rintro _ (rfl|rfl|rfl|rfl) <;> decide

private theorem normal (ready : (c::cs).foldl (countPlain lists) (some d) = some n) :
    select c cs = .token ∨ (select c cs = .space ∧ ¬bracket c) := by
  have unquoted : ¬Quote c := by rintro (rfl|rfl) <;> simp [countPlain,blocked] at ready
  have note : c ≠ '#' ∧ c ≠ '/' := by constructor <;> rintro rfl <;> simp [countPlain,blocked] at ready
  have binary : ¬(c = 'b' ∧ prefixWidth cs ≠ 0) := by
    rintro ⟨rfl,mark⟩
    rcases prefixWidth_cases mark with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [countPlain,blocked] at ready
  unfold select
  split
  · rename_i lf; subst c; right; exact ⟨rfl,by unfold bracket; decide⟩
  split
  · rename_i ws; right; refine ⟨rfl,?_⟩
    rcases ws with rfl|rfl|rfl <;> unfold bracket <;> decide
  simp [note.1,note.2,unquoted,binary]

theorem projection (scan : Scan path site src result) (ok : result = .ok ts)
    (ready : src.foldl (countPlain lists) (some d) = some n) :
    ts.foldl (fun z t => groupDepth lists z (singleByte t.text)) d = n := by
  induction scan generalizing ts d with
  | eof => cases ok; cases ready; simp [depth_eq,Vive.Surface.Site.token]
  | reject _ => cases ok
  | @consume c cs piece rest site result best live tail ih =>
    cases result with
    | error e => cases ok
    | ok after =>
      cases ok
      have category := normal ready
      rw [best.split,List.foldl_append] at ready
      cases first : piece.foldl (countPlain lists) (some d) with
      | none => simp [first,blocked] at ready
      | some k =>
        rw [first] at ready
        have valid := best.valid
        have step : ((select c cs).keep site piece).foldl (fun z t => groupDepth lists z (singleByte t.text)) d = k := by
          rcases category with visible | ⟨silent,unmarked⟩
          · rw [visible] at valid ⊢
            exact token valid first
          · rw [silent] at valid ⊢
            change piece = [c] at valid
            simp [bracket] at unmarked
            simp [valid,countPlain,unmarked] at first
            exact first.2
        rw [List.foldl_append,step]
        exact ih rfl ready

end ViveProofs.Grammar.Lexer.Parentheses
