-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented
import ViveProofs.Grammar.Lexer.Scanning
import ViveProofs.Text.Window

/-! ASCII rows containing no quote or possible comment opener can count
    parentheses by byte. Each delimiter is a complete punctuation token. -/
namespace ViveProofs.Grammar.Lexer.Parentheses
open Vive.Source.Rows (plainDepth)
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
    cases words : s.toList with
    | nil => rw [words] at hit; contradiction
    | cons x xs =>
      rw [words] at hit
      have eq := Option.some.inj hit
      subst x
      have tail : xs = [] := by
        by_cases ne : xs = []
        · exact ne
        · have pos := Text.width_pos ne
          rw [words,Text.width_cons,small.size] at size
          omega
      exact String.ext (words.trans (by rw [tail]))
  · rintro rfl
    exact ⟨by change width [c] = 1; simp [small.size],rfl⟩

theorem depthAfter_eq (word : String) (d : Nat) :
    depthAfter word d = if word == "(" then d+1 else if word == ")" then d-1 else d := by
  have op := singleByte_eq word (c:='(') (by decide) (by decide)
  have cl := singleByte_eq word (c:=')') (by decide) (by decide)
  simp only [depthAfter,beq_iff_eq,op,cl]

theorem depthBefore_eq (word : String) (d : Nat) :
    depthBefore word d = if word == ")" then d+1 else if word == "(" then d-1 else d := by
  have op := singleByte_eq word (c:='(') (by decide) (by decide)
  have cl := singleByte_eq word (c:=')') (by decide) (by decide)
  simp only [depthBefore,beq_iff_eq,op,cl]

def countPlain (depth : Option Nat) (c : Char) :=
  if ¬Ascii c || c == '"' || c == '`' || c == '#' || c == '/' then none
  else if c == '(' then depth.map (·+1)
  else if c == ')' then depth.map (·-1)
  else depth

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

private theorem bytes (h : Suffix s i (xs ++ ys)) (stop : j = i + width xs)
    (e : j ≤ s.utf8ByteSize) : plainDepth.scan s i j d e = xs.foldl countPlain (some d) := by
  induction xs generalizing i d with
  | nil =>
    simp only [Text.width_nil,Nat.add_zero] at stop
    have last : ¬i < j := by omega
    rw [plainDepth.scan,dif_neg last]; rfl
  | cons c cs ih =>
    have here : Suffix s i (c :: (cs ++ ys)) := h
    have live : i < j := by have := c.utf8Size_pos; simp only [Text.width_cons] at stop;omega
    rw [plainDepth.scan,dif_pos live,here.getByte,List.foldl_cons]
    by_cases small : Ascii c
    · have low : ¬ Text.lead c ≥ 128 := by
        change ¬ (Text.lead c).toNat ≥ 128
        rw [small.lead,small.value]
        exact Nat.not_le_of_gt small
      have eq (m : Char) (hm : Ascii m) : (Text.lead c == ascii m) = (c == m) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [beq_iff_eq] using lead_eq hm (c := c)
      simp only [countPlain,small,not_true_eq_false,low,decide_false,Bool.false_or,
        eq '"' (by decide),eq '`' (by decide),eq '#' (by decide),eq '/' (by decide),
        eq '(' (by decide),eq ')' (by decide)]
      have t : Suffix s (i+1) (cs ++ ys) := by simpa [small.size] using here.tail
      have end_ : j = i+1 + width cs := by simpa [small.size,Nat.add_assoc] using stop
      split
      · exact (blocked _).symm
      · split <;> (try split) <;> exact ih t end_
    · have high : Text.lead c ≥ 128 := wide_lead small
      simp [high,countPlain,small,blocked]

theorem plain_window (h : Suffix s i (xs ++ ys)) :
    plainDepth (window s i xs) d = xs.foldl countPlain (some d) := by
  have valid : i + width xs ≤ s.utf8ByteSize := by rw [h.size,Text.width_append]; omega
  simp only [plainDepth,window,Nat.min_eq_left valid]
  exact bytes h rfl valid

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
  simp [depthAfter_eq,l,r,same]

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
      · rcases par with rfl|rfl <;> simpa [countPlain,depthAfter_eq,show Ascii '(' by decide,show Ascii ')' by decide] using ready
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
  | eof => cases ok; cases ready; simp [depthAfter_eq,Vive.Surface.Site.token]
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
