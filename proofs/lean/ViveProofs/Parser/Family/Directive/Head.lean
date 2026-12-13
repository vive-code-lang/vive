-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Directive.First
import ViveProofs.Grammar.Lexer.Scanning
import ViveProofs.CoreSyntax.Headers.Prefix.Word

/-! The physical-row recognizer consumes a keyword, its exact suffix
    and intervening trivia. Its decision applies equally to a copied
    line and to a window of a file. -/
namespace ViveProofs.Parser.Family.Directive
open Vive.Surface.Frame.FamilyDirective
open Text (window width Suffix)

def Gap (tail : List Char) :=
  tail.head?.any Char.isWhitespace ∨ ∃ xs, tail = "/*".toList ++ xs

def Prefix (name : String) (row tail : List Char) := row = name.toList ++ tail ∧ Gap tail

private theorem comment (h : Suffix src i (tail ++ rest)) :
    ((window src i tail).dropPrefix? "/*".toSubstring).isSome ↔ ∃ xs, tail = "/*".toList ++ xs := by
  rw [Option.isSome_iff_exists]
  simp only [h.dropPrefix_window]
  constructor
  · rintro ⟨_,xs,same,_⟩; exact ⟨xs,same⟩
  · rintro ⟨xs,same⟩; exact ⟨_,xs,same,rfl⟩

theorem gap_iff (h : Suffix src i (tail ++ rest)) : gap (window src i tail) ↔ Gap tail := by
  simp only [gap,Gap,Bool.or_eq_true,comment h,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Text.window_empty]
  cases tail with
  | nil => simp
  | cons c more => rw [h.front_window]; simp

private theorem remaining (h : Suffix src i (row ++ rest)) (match_ : row = pre ++ tail) :
    Suffix src (i+width pre) (tail ++ rest) := by
  rw [match_,List.append_assoc] at h
  exact Suffix.advance h

theorem after_iff (h : Suffix src i (row ++ rest)) :
    after (window src i row) name = some suffix ↔
      ∃ tail, Prefix name row tail ∧ suffix = window src (i+width name.toList) tail := by
  rw [after,CoreSyntax.Headers.Prefix.dropPrefix_eq h,Option.filter_eq_some,Option.mem_def,h.dropPrefix_window]
  constructor
  · rintro ⟨⟨tail,match_,rfl⟩,trivia⟩
    exact ⟨tail,⟨match_,(gap_iff (remaining h match_)).mp trivia⟩,rfl⟩
  · rintro ⟨tail,⟨match_,trivia⟩,rfl⟩
    exact ⟨⟨tail,match_,rfl⟩,(gap_iff (remaining h match_)).mpr trivia⟩

def Starts (row : List Char) (name : String) := ∃ tail, Prefix name row tail

theorem starts_iff (h : Suffix src i (row ++ rest)) : starts (window src i row) name ↔ Starts row name := by
  rw [starts,Option.isSome_iff_exists]
  simp only [after_iff h]
  constructor
  · rintro ⟨_,tail,match_,_⟩; exact ⟨tail,match_⟩
  · rintro ⟨tail,match_⟩; exact ⟨_,tail,match_,rfl⟩

def Pair (a b : String) (row rest : List Char) :=
  ∃ tail, Prefix a row tail ∧ First (tail ++ rest) (width tail) b

abbrev Selection := Pair "static" "for"

private theorem unwrapped (x : Except String (Option String)) : x.toOption.join = some word ↔ x = .ok (some word) := by
  cases x <;> simp [Except.toOption]

private theorem anyWord (x : Option α) (p : α → Bool) : x.any p ↔ ∃ y, x = some y ∧ p y := by cases x <;> simp

private theorem pair_iff (h : Suffix src i (row ++ rest)) :
    ((after (window src i row) a).any fun tail =>
      (nextWord tail.str tail.stopPos.byteIdx tail.startPos.byteIdx).toOption.join == some b) ↔ Pair a b row rest := by
  unfold Pair
  rw [anyWord]
  simp only [after_iff h,beq_iff_eq,unwrapped]
  constructor
  · rintro ⟨_,⟨tail,match_,rfl⟩,word⟩
    exact ⟨tail,match_,(next_iff (remaining h match_.1) _).mp word⟩
  · rintro ⟨tail,match_,word⟩
    exact ⟨_,⟨tail,match_,rfl⟩,(next_iff (remaining h match_.1) _).mpr word⟩

theorem keyword_iff (h : Suffix src i (row ++ rest)) :
    keyword? (window src i row) = some key ↔ Pair "static" key row rest := by
  rw [←pair_iff h]
  unfold keyword?
  cases after (window src i row) "static" <;> simp

theorem selection_iff (h : Suffix src i (row ++ rest)) : selection (window src i row) ↔ Selection row rest := by
  simp only [selection,beq_iff_eq,keyword_iff h,Selection]

def ShortBinding (row : List Char) :=
  ∃ ts : Array Vive.Surface.Token, Grammar.Lexer.Scan true "" (.atPosition 1 1) row (.ok ts.toList) ∧
    ∃ marker, ts[if ts[1]!.text = "{" then 4 else 2]? = some marker ∧
      marker.text = ":=" ∧ marker.line = ts[0]!.line

private theorem short_form (row : List Char) :
    ShortBinding row ↔ ∃ ts, Vive.Surface.lexFrame "" (String.mk row) 1 = .ok ts ∧ shortBinding ts 0 := by
  unfold ShortBinding
  have scan (ts : Array Vive.Surface.Token) :
      Vive.Surface.lexFrame "" (String.mk row) 1 = .ok ts ↔ Grammar.Lexer.Scan true "" (.atPosition 1 1) row (.ok ts.toList) :=
    Grammar.Lexer.lexMixed_ok_iff
  simp only [scan,shortBinding,anyWord,Bool.and_eq_true,beq_iff_eq,Nat.zero_add]

def Control (row rest : List Char) :=
  ∃ k, Pair "static" k row rest ∧ (k = "for" ∨ k ∈ ["let","if","else"] ∨ ShortBinding row)

theorem control_iff (h : Suffix src i (row ++ rest)) : control (window src i row) ↔ Control row rest := by
  unfold Vive.Surface.Frame.FamilyDirective.control control? Control
  simp only [←keyword_iff h,h.window_string,short_form]
  cases keyword? (window src i row) with
  | none => simp
  | some key =>
    by_cases known : key = "for" ∨ key ∈ ["let","if","else"]
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,←or_assoc] at known
    · simp [staged,←or_assoc,known]
    · cases Vive.Surface.lexFrame "" (String.mk row) 1 <;> simp [staged,←or_assoc,known,guard,Except.toOption] <;> split <;> simp_all

open CoreSyntax.Headers.Prefix (Word)

def WithVisibility (row : List Char) (p : List Char → Prop) :=
  (¬(∃ used body, Word "pub" row used body) ∧ p row) ∨
    ∃ used body, Word "pub" row used body ∧ p body

private theorem head_iff (h : Suffix src i (row ++ rest)) (f : Substring → Bool)
    (p : List Char → Prop) (bare : ∀ {j xs}, Suffix src j (xs ++ rest) → (f (window src j xs) ↔ p xs)) :
    f (head (window src i row)) ↔ WithVisibility row p := by
  have cut (x) := CoreSyntax.Headers.Prefix.after_iff (key:="pub") (next_:=x) h
  unfold head WithVisibility
  cases found : Vive.Source.RowHead.after? (window src i row) "pub" with
  | none =>
    have no : ¬∃ used body, Word "pub" row used body := by
      rintro ⟨used,body,word⟩
      have hit := (cut _).mpr ⟨used,body,word,rfl⟩
      rw [found] at hit; cases hit
    exact ⟨fun ok => .inl ⟨no,(bare h).mp ok⟩, fun
      | .inl ⟨_,ok⟩ => (bare h).mpr ok
      | .inr ⟨_,_,yes,_⟩ => (no ⟨_,_,yes⟩).elim⟩
  | some x =>
    obtain ⟨used,body,word,rfl⟩ := (cut x).mp found
    constructor
    · exact fun ok => .inr ⟨_,_,word,(bare (word.after h)).mp ok⟩
    · rintro (⟨no,_⟩|⟨a,b,other,ok⟩)
      · exact (no ⟨_,_,word⟩).elim
      · have eq := Option.some.inj (found.symm.trans ((cut _).mpr ⟨a,b,other,rfl⟩))
        rw [eq]; exact (bare (other.after h)).mpr ok

def Assembly (row rest : List Char) := WithVisibility row (fun xs => Pair "asm" "fragment" xs rest)

theorem assembly_iff (h : Suffix src i (row ++ rest)) : assembly (window src i row) ↔ Assembly row rest :=
  head_iff h (fun s => pair s "asm" "fragment") _ (fun cut => pair_iff cut)

def Applies (row rest : List Char) := Starts row "instantiate" ∨ Pair "defaults" ".." row rest

theorem applies_iff (h : Suffix src i (row ++ rest)) : applies (window src i row) ↔ Applies row rest := by
  rw [applies,Applies,Bool.or_eq_true,starts_iff h,pair,pair_iff h]

def Statement (row rest : List Char) := WithVisibility row (Starts · "fragment") ∨ Assembly row rest

def Definition (row rest : List Char) := WithVisibility row (Starts · "family") ∨ Statement row rest

theorem statement_iff (h : Suffix src i (row ++ rest)) : statement (window src i row) ↔ Statement row rest := by
  change (starts (head (window src i row)) "fragment" || assembly (window src i row)) ↔ _
  rw [Bool.or_eq_true,assembly_iff h,Statement]
  exact or_congr_left (head_iff h (starts · "fragment") _ (fun cut => starts_iff cut))

theorem defines_iff (h : Suffix src i (row ++ rest)) : defines (window src i row) ↔ Definition row rest := by
  change (starts (head (window src i row)) "family" || statement (window src i row)) ↔ _
  rw [Bool.or_eq_true,statement_iff h,Definition]
  exact or_congr_left (head_iff h (starts · "family") _ (fun cut => starts_iff cut))

def Invocation (row : List Char) :=
  row.head?.any Char.isWhitespace ∧ Starts (row.dropWhile Char.isWhitespace) "expand"

theorem invokes_iff (h : Suffix src i (row ++ rest)) : invokes (window src i row) ↔ Invocation row := by
  rw [invokes,h.trimLeft_window,Bool.and_eq_true,starts_iff (h.afterWhile _)]
  cases row with
  | nil =>
    have none_ : ¬Starts [] "expand" := by rintro ⟨_,eq,_⟩; cases eq
    simp [Invocation,none_]
  | cons c cs => rw [h.front_window]; rfl

def Recognized (row rest : List Char) :=
  Selection row rest ∨ Definition row rest ∨ Applies row rest ∨ Invocation row

theorem any_iff (h : Suffix src i (row ++ rest)) :
    Vive.Surface.Frame.FamilyDirective.any (window src i row) ↔ Recognized row rest := by
  simp only [Vive.Surface.Frame.FamilyDirective.any,Recognized,defines_iff h,Bool.or_eq_true,
    selection_iff h,applies_iff h,invokes_iff h,or_assoc]

end ViveProofs.Parser.Family.Directive
