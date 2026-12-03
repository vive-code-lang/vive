-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

/-! The text carried by a large JSON integer. The grammar assigns each canonical
    decimal numeral its mathematical value. Rendering and parsing use Lean's
    string operations, including the substring scanner after a minus sign. -/

namespace ViveProofs.Wire
open Text

/-- Appending a digit to a positive prefix excludes leading zeros. -/
inductive Numeral : Nat → List Char → Prop
  | one (hd : d < 10) : Numeral d [Nat.digitChar d]
  | more (hs : Numeral n cs) (hn : 0 < n) (hd : d < 10) :
      Numeral (n * 10 + d) (cs ++ [Nat.digitChar d])

private theorem digit (h : d < 10) :
    (Nat.digitChar d).isDigit = true ∧ (Nat.digitChar d).toNat = 48 + d := by
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
      d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Numeral.nonempty (h : Numeral n cs) : cs ≠ [] := by
  cases h <;> simp

theorem Numeral.digits (h : Numeral n cs) : ∀ c ∈ cs, c.isDigit = true := by
  induction h with
  | one hd => simpa using (digit hd).1
  | more hs hn hd ih =>
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with p | rfl
    · exact ih c p
    · exact (digit hd).1

private def addDigit (n : Nat) (c : Char) := n * 10 + (c.toNat - '0'.toNat)

private theorem Numeral.value (h : Numeral n cs) : cs.foldl addDigit 0 = n := by
  have zero : '0'.toNat = 48 := rfl
  induction h with
  | one hd => simp [addDigit, (digit hd).2, zero, Nat.add_sub_cancel_left]
  | more hs hn hd ih => simp [List.foldl_append, ih, addDigit, (digit hd).2, zero, Nat.add_sub_cancel_left]

private theorem Numeral.exists_for (n : Nat) : ∃ cs, Numeral n cs := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 10
    · exact ⟨_, .one small⟩
    obtain ⟨cs, hcs⟩ := ih (n / 10) (by omega)
    have hm := hcs.more (d := n % 10) (by omega) (by omega)
    have eq : n / 10 * 10 + n % 10 = n := by omega
    rw [eq] at hm
    exact ⟨_, hm⟩

private theorem Numeral.renderAux (h : Numeral n cs) (hf : n < fuel) (acc : List Char) :
    Nat.toDigitsCore 10 fuel n acc = cs ++ acc := by
  induction h generalizing fuel acc with
  | @one d hd =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have div : d / 10 = 0 := by omega
      have rem : d % 10 = d := by omega
      simp [Nat.toDigitsCore, div, rem]
  | @more n cs d hs hn hd ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have div : (n * 10 + d) / 10 = n := by omega
      have rem : (n * 10 + d) % 10 = d := by omega
      simp only [Nat.toDigitsCore, div, rem, if_neg (Nat.ne_of_gt hn)]
      rw [ih (by omega)]
      simp

private theorem Numeral.render (h : Numeral n cs) : toString n = String.mk cs := by
  change String.mk (Nat.toDigitsCore 10 (n+1) n []) = _
  rw [h.renderAux (by omega), List.append_nil]

theorem Numeral.rendered (n : Nat) : Numeral n (toString n).toList := by
  obtain ⟨_,h⟩ := Numeral.exists_for n
  rw [h.render]
  exact h

/-- A single optional minus sign followed by a numeral. Its magnitude must be
    positive when the sign is present. -/
def Decimal : Int → String → Prop
  | .ofNat n, s => Numeral n s.toList
  | .negSucc n, s => ∃ cs, s = String.mk ('-' :: cs) ∧ Numeral (n+1) cs

theorem decimal_iff (n : Int) (text : String) : Decimal n text ↔ text = toString n := by
  cases n with
  | ofNat n =>
    constructor
    · intro h
      exact (Numeral.render h).symm
    · rintro rfl
      exact Numeral.rendered n
  | negSucc n =>
    change (∃ cs, text = String.mk ('-' :: cs) ∧ Numeral (n+1) cs) ↔ text = "-" ++ toString (n+1)
    constructor
    · rintro ⟨cs, rfl, h⟩
      rw [h.render]
      rfl
    · rintro rfl
      obtain ⟨cs, h⟩ := Numeral.exists_for (n+1)
      exact ⟨cs, by rw [h.render]; rfl, h⟩

private theorem Numeral.parseSuffix (h : Numeral n cs) {i : String.Pos}
    (suffix : Suffix s i.byteIdx cs) :
    (⟨s, i, s.endPos⟩ : Substring).toNat? = some n := by
  have valid : (⟨s, i, s.endPos⟩ : Substring).isNat := by
    simp only [Substring.isNat, Substring.all, Substring.any, Bool.not_eq_true', suffix.all]
    exact h.digits
  rw [Substring.toNat?, if_pos valid]
  change some (String.foldlAux addDigit s s.endPos i 0) = _
  rw [suffix.foldl, h.value]

theorem Numeral.parse {s : String} (h : Numeral n s.toList) : s.toNat? = some n := by
  have full : s.isEmpty = false := by
    have hn := h.nonempty
    cases s with
    | mk cs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        have ne := (Suffix.start (String.mk (c :: cs))).not_end
        simp [String.isEmpty, ne.symm]
  have sub := h.parseSuffix (i := 0) (Suffix.start s)
  simpa [String.toNat?, String.isNat, full, String.all, String.any, String.foldl,
    Substring.toNat?, Substring.isNat, Substring.all, Substring.any, Substring.foldl] using sub

theorem Decimal.parse (h : Decimal n text) : text.toInt? = some n := by
  cases n with
  | ofNat n =>
    have positive : text.get 0 ≠ '-' := by
      have hn := Numeral.nonempty h
      rcases text with ⟨_ | ⟨c, cs⟩⟩
      · contradiction
      · have first : (String.mk (c :: cs)).get 0 = c := (Suffix.start _).char
        have dc := Numeral.digits h c (by simp)
        rw [first]
        intro e
        rw [e] at dc
        contradiction
    simp [String.toInt?, positive, Numeral.parse h]
  | negSucc n =>
    obtain ⟨cs, rfl, mag⟩ := h
    let s := String.mk ('-' :: cs)
    have start : Suffix s 0 ('-' :: cs) := Suffix.start s
    have sign : s.get 0 = '-' := start.char
    change s.toInt? = _
    rw [String.toInt?, if_pos sign, start.drop_one, mag.parseSuffix (i := s.next 0) start.next_tail]
    rfl

theorem parse_rendered (n : Int) : (toString n).toInt? = some n :=
  ((decimal_iff n _).mpr rfl).parse

end ViveProofs.Wire
