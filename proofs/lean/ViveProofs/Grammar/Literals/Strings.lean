-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.ByteLiterals

/-! Raw Unicode text and scalar escapes under S-LEX-001. -/
namespace ViveProofs.Grammar.Lexical

open Vive.Core.ByteLiterals (hex)

private inductive Mode where
  | text
  | code (value : Option Nat)

private def stringBody : Mode → List Char → Bool
  | .text, ['"'] => true
  | .text, '\\' :: 'u' :: '{' :: rest => stringBody (.code none) rest
  | .text, '\\' :: c :: rest =>
      ['\\', '"', 'n', 'r', 't', '0'].contains c && stringBody .text rest
  | .text, c :: rest => c != '"' && c != '\n' && c != '\\' && stringBody .text rest
  | .code (some n), '}' :: rest => decide n.isValidChar && stringBody .text rest
  | .code n, c :: rest =>
      match hex c with
      | some d => stringBody (.code (some (n.getD 0 * 16 + d))) rest
      | none => false
  | _, [] => false

/-- Surface strings use Unicode scalar escapes. Each raw Lean character
already carries a proof that it is a scalar. -/
def stringLiteral (text : String) : Bool :=
  match text.toList with
  | '"' :: rest => stringBody .text rest
  | _ => false

/-- The natural value of a sequence of hexadecimal digits in source order. -/
def hexCode : List Char → Nat → Option Nat
  | [], n => some n
  | c :: cs, n => (hex c).bind fun d => hexCode cs (n * 16 + d)

/-- Every raw scalar is preserved. Escapes each emit one scalar, with
    Unicode escapes written as one or more hexadecimal digits inside braces. -/
inductive TextBody : List Char → List Char → Prop
  | close : TextBody ['"'] []
  | raw (mark : c ≠ '"') (line : c ≠ '\n') (slash : c ≠ '\\') (tail : TextBody cs xs) :
      TextBody (c :: cs) (c :: xs)
  | short (esc : ByteLiterals.Short c byte) (tail : TextBody cs xs) :
      TextBody ('\\' :: c :: cs) (Char.ofNat byte.toNat :: xs)
  | unicode (nonempty : ds ≠ []) (value : hexCode ds 0 = some n) (valid : n.isValidChar)
      (tail : TextBody cs xs) :
      TextBody ('\\' :: 'u' :: '{' :: (ds ++ '}' :: cs)) (Char.ofNat n :: xs)

def TextLiteral (text contents : String) := ∃ rest, text.toList = '"' :: rest ∧ TextBody rest contents.toList

private theorem escape (c : Char) :
    ['\\', '"', 'n', 'r', 't', '0'].contains c ↔ ∃ byte, ByteLiterals.Short c byte := by
  simp [ByteLiterals.Short, exists_or, or_left_comm]

private theorem short_not_u (b : ByteLiterals.Short c byte) : c ≠ 'u' := by
  intro eq
  cases eq
  simp [ByteLiterals.Short] at b

private theorem digit_not_end (d : hex c = some n) : c ≠ '}' := by
  rintro rfl
  have no : hex '}' = none := by decide
  rw [no] at d
  contradiction

private theorem code_result (has : ds ≠ [] ∨ (acc : Option Nat).isSome)
    (val : hexCode ds (acc.getD 0) = some n) :
    stringBody (.code acc) (ds ++ '}' :: rest) = (decide n.isValidChar && stringBody .text rest) := by
  induction ds generalizing acc with
  | nil =>
    cases acc with
    | none => simp at has
    | some a => cases Option.some.inj val; rw [List.nil_append, stringBody.eq_5]; rfl
  | cons c cs ih =>
    obtain ⟨digit,hit,restVal⟩ := Option.bind_eq_some.mp val
    have ne := digit_not_end hit
    rw [List.cons_append, stringBody.eq_6 _ _ _ (fun _ _ e => ne e), hit]
    exact ih (.inr rfl) restVal

/-- A Unicode escape containing only hex digits forms a string exactly
when it is nonempty and denotes a scalar outside the surrogate interval. -/
theorem unicode_escape (s : List Char) (h : hexCode s 0 = some n) :
    stringLiteral (String.mk (['"', '\\', 'u', '{'] ++ s ++ ['}', '"'])) = true ↔
      s ≠ [] ∧ n.isValidChar := by
  by_cases empty : s = []
  · simp [empty, stringLiteral, stringBody, hex]
  · change stringBody (.code none) (s ++ ['}', '"']) = true ↔ _
    rw [code_result (acc := none) (.inl empty) h]
    simp [stringBody, empty]

private theorem TextBody.check (h : TextBody cs xs) : stringBody .text cs := by
  induction h with
  | close => rfl
  | raw mark line slash _ ih => simp [stringBody, mark, line, slash, ih]
  | short esc _ ih =>
    have ne := short_not_u esc
    rw [stringBody.eq_3 _ _ (fun _ h _ => ne h), Bool.and_eq_true]
    exact ⟨(escape _).mpr ⟨_,esc⟩,ih⟩
  | unicode live value valid _ ih =>
    rw [stringBody.eq_2, code_result (acc := none) (.inl live) value, Bool.and_eq_true]
    exact ⟨decide_eq_true valid,ih⟩

private def Parsed : Mode → List Char → Prop
  | .text, cs => ∃ xs, TextBody cs xs
  | .code acc, cs => ∃ ds tail n xs, cs = ds ++ '}' :: tail ∧ (ds ≠ [] ∨ acc.isSome) ∧
      hexCode ds (acc.getD 0) = some n ∧ n.isValidChar ∧ TextBody tail xs

private theorem of_check (ok : stringBody mode cs) : Parsed mode cs := by
  fun_induction stringBody mode cs with
  | case1 => exact ⟨_, .close⟩
  | case2 rest ih =>
    rw [stringBody.eq_2] at ok
    obtain ⟨_,_,_,_,rfl,has,value,valid,tail⟩ := ih ok
    exact ⟨_,.unicode (has.resolve_right (by decide)) value valid tail⟩
  | case3 c rest notU ih =>
    rw [stringBody.eq_3 _ _ notU, Bool.and_eq_true, escape] at ok
    obtain ⟨⟨_,esc⟩,yes⟩ := ok
    obtain ⟨_,tail⟩ := ih yes
    exact ⟨_,.short esc tail⟩
  | case4 c rest notEnd notU notSlash ih =>
    rw [stringBody.eq_4 _ _ notEnd notU notSlash] at ok
    simp only [Bool.and_eq_true, bne_iff_ne] at ok
    obtain ⟨⟨⟨mark,line⟩,slash⟩,yes⟩ := ok
    obtain ⟨_,tail⟩ := ih yes
    exact ⟨_,.raw mark line slash tail⟩
  | case5 n rest ih =>
    rw [stringBody.eq_5, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨_,tail⟩ := ih ok.2
    exact ⟨[],rest,n,_,rfl,.inr rfl,rfl,ok.1,tail⟩
  | case6 acc c rest notEnd digit hit ih =>
    rw [stringBody.eq_6 _ _ _ notEnd,hit] at ok
    obtain ⟨ds,_,_,_,rfl,_,val,valid,tail⟩ := ih ok
    exact ⟨c :: ds,_,_,_,rfl,.inl (by simp),by rw [hexCode,hit]; exact val,valid,tail⟩
  | case7 acc c rest notEnd miss =>
    rw [stringBody.eq_6 _ _ _ notEnd,miss] at ok
    contradiction
  | case8 => rw [stringBody.eq_7] at ok; contradiction

theorem text_literal_iff (text : String) : stringLiteral text ↔ ∃ contents, TextLiteral text contents := by
  unfold stringLiteral
  constructor
  · intro h
    split at h
    · rename_i rest eq
      obtain ⟨xs,valid⟩ := of_check h
      exact ⟨String.mk xs,rest,eq,valid⟩
    · contradiction
  · rintro ⟨_,_,eq,body⟩
    rw [eq]
    exact body.check

private theorem code_split (left : hexCode xs a = some n) (right : hexCode ys b = some m)
    (eq : xs ++ '}' :: after = ys ++ '}' :: rest) : xs = ys ∧ after = rest := by
  induction xs generalizing ys a b with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,(List.cons.inj eq).2⟩
    | cons c cs =>
      obtain ⟨_,digit,_⟩ := Option.bind_eq_some.mp right
      exact (digit_not_end digit (List.cons.inj eq).1.symm).elim
  | cons c cs ih =>
    obtain ⟨_,digit,more⟩ := Option.bind_eq_some.mp left
    cases ys with
    | nil => exact (digit_not_end digit (List.cons.inj eq).1).elim
    | cons d ds =>
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp right
      obtain ⟨rfl,same⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := ih more tail same
      exact ⟨rfl,rfl⟩

private theorem short_same (a : ByteLiterals.Short c b) (d : ByteLiterals.Short c byte) : b = byte :=
  Option.some.inj ((ByteLiterals.short_iff.mpr a).symm.trans (ByteLiterals.short_iff.mpr d))

private theorem short_utf8 (v : ByteLiterals.Short c byte) :
    String.utf8EncodeChar (Char.ofNat byte.toNat) = [byte] := by
  simp [ByteLiterals.Short] at v
  rcases v with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

private theorem unicode_inv (h : TextBody ('\\' :: 'u' :: '{' :: rest) ys) :
    ∃ ds tail n xs, rest = ds ++ '}' :: tail ∧ ys = Char.ofNat n :: xs ∧
      hexCode ds 0 = some n ∧ TextBody tail xs := by
  cases h with
  | raw _ _ slash _ => contradiction
  | short esc _ => exact (short_not_u esc rfl).elim
  | unicode _ code _ tail => exact ⟨_,_,_,_,rfl,rfl,code,tail⟩

private theorem TextBody.same (x : TextBody input xs) (y : TextBody input ys) : xs = ys := by
  induction x generalizing ys with
  | close => cases y <;> first | rfl | contradiction
  | raw mark line slash _ ih =>
    cases y with
    | close | short | unicode => contradiction
    | raw _ _ _ tail => rw [ih tail]
  | short esc _ ih =>
    cases y with
    | raw => contradiction
    | unicode => exact (short_not_u esc rfl).elim
    | short esc' tail => rw [short_same esc esc', ih tail]
  | unicode _ code _ tail ih =>
    obtain ⟨_,_,_,_,source,rfl,val,more⟩ := unicode_inv y
    obtain ⟨rfl,rfl⟩ := code_split code val source
    rw [code] at val
    rw [Option.some.inj val, ih more]

private theorem TextBody.bytes (x : TextBody input xs) (y : ByteLiterals.Body input ys) :
    xs.flatMap String.utf8EncodeChar = ys := by
  induction x generalizing ys with
  | close => cases y <;> first | rfl | contradiction
  | raw mark line slash _ ih =>
    cases y with
    | endMark | escaped | hex => contradiction
    | raw _ _ tail => rw [List.flatMap_cons, ih tail]
  | short esc _ ih =>
    cases y with
    | raw => contradiction
    | hex => exact (esc.not_hex rfl).elim
    | escaped esc' tail => rw [List.flatMap_cons, short_utf8 esc, short_same esc esc', ih tail]; rfl
  | unicode =>
    cases y with
    | raw => contradiction
    | escaped esc _ => exact (short_not_u esc rfl).elim

theorem TextLiteral.unique (x : TextLiteral text a) (y : TextLiteral text b) : a = b := by
  obtain ⟨_,eq,body⟩ := x
  obtain ⟨_,r,other⟩ := y
  cases (List.cons.inj (eq.symm.trans r)).2
  exact String.ext (body.same other)

/-- If a spelling is usable both as text and as a physical operand,
    its decoded bytes are the UTF-8 encoding of its scalar contents. -/
theorem TextLiteral.bytes (x : TextLiteral text value) (y : ByteLiterals.Literal text payload) :
    value.toUTF8.data.toList = payload := by
  obtain ⟨_,eq,body⟩ := x
  obtain ⟨_,r,other⟩ := y
  cases (List.cons.inj (eq.symm.trans r)).2
  exact body.bytes other

private theorem hex_other (h : hex c = some d) (unknown : hex a = none) : c ≠ a := by
  rintro rfl
  rw [unknown] at h
  contradiction

private theorem code_quoted (val : hexCode ds start = some n) (tail : Lexer.ThroughQuote '"' rest) :
    Lexer.ThroughQuote '"' (ds ++ rest) := by
  induction ds generalizing start with
  | nil => exact tail
  | cons c ds ih =>
    obtain ⟨_,digit,more⟩ := Option.bind_eq_some.mp val
    exact .plain (hex_other digit (by decide)) (hex_other digit (by decide)) (hex_other digit (by decide)) (ih more)

private theorem short_line (h : ByteLiterals.Short c byte) : c ≠ '\n' := by
  rintro rfl
  simp [ByteLiterals.Short] at h

theorem TextBody.quoted (b : TextBody input xs) : Lexer.ThroughQuote '"' input := by
  induction b with
  | close => exact .close
  | raw mark line slash _ ih => exact .plain line mark slash ih
  | short esc _ ih => exact .slash (.escaped (short_line esc) ih)
  | unicode _ code _ _ ih =>
    have inside := code_quoted code (rest := '}' :: _) (.plain (by decide) (by decide) (by decide) ih)
    exact .slash (.escaped (by decide) (.plain (by decide) (by decide) (by decide) inside))

end ViveProofs.Grammar.Lexical
