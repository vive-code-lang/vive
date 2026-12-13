-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Ordinals

import ViveProofs.Wire.Decimal
import ViveProofs.Text.Natural
import ViveProofs.Text.Prefix
import ViveProofs.Text.Split

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

private theorem decimal_first (n : Nat) : (toString n).front.isDigit := by
  let text := toString n
  have numeral : Wire.Numeral n text.toList := Wire.Numeral.rendered n
  cases eq : text.toList with
  | nil => exact (numeral.nonempty eq).elim
  | cons c cs =>
    have atStart : Text.Suffix text 0 (c::cs) := eq ▸ Text.Suffix.start text
    change (text.get ⟨0⟩).isDigit = true
    rw [atStart.char]
    exact numeral.digits c (by rw [eq]; simp)

private theorem decimal_plain {ch : Char} (nonDigit : ch.isDigit = false) (n : Nat) :
    ch ∉ (toString n).toList := by
  intro hit
  have h := (Wire.Numeral.rendered n).digits ch hit
  rw [nonDigit] at h
  contradiction

private theorem decimal_prefix (n : Nat) {ch : Char} (nonDigit : ch.isDigit = false) :
    (toString n).startsWith (String.mk ['0',ch]) = false := by
  cases prefix_ : (toString n).startsWith (String.mk ['0',ch]) with
  | false => rfl
  | true =>
    obtain ⟨_,eq⟩ := (Text.startsWith_iff ..).mp prefix_
    exact (decimal_plain nonDigit n (by rw [eq]; simp)).elim

theorem word_rendered {n : Nat} (fits : n < 2^64) :
    Vive.Core.wordLiteral? (toString n) = .ok (some n.toUInt64) := by
  have decimal := (Wire.Numeral.rendered n).parse (s := toString n)
  have lower : (toString n).startsWith "0x" = false := decimal_prefix n (ch := 'x') (by decide)
  have upper : (toString n).startsWith "0X" = false := decimal_prefix n (ch := 'X') (by decide)
  simp [Vive.Core.wordLiteral?,decimal_first,lower,upper,decimal,fits,pure,Except.pure,bind,Except.bind]

def render (entry : Entry) : String := entry.1 ++ "=" ++ toString entry.2

theorem assigned_rendered (valid : Grammar.Lexical.Name key) (fits : val < 2^64) :
    Assigned (render (key,val)) next key val := by
  have name : '=' ∉ key.toList := valid.excludes (by
    unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    decide)
  have value : '=' ∉ (toString val).toList := decimal_plain (by decide) val
  have marker : (render (key,val)).contains '=' := by
    apply (Text.contains_iff ..).mpr
    simp [render]
  have digits := (Text.toNat_iff _).mp ((Wire.Numeral.rendered val).parse (s := toString val))
  have plain := (Text.isNat_iff _).mpr ⟨digits.present, digits.digits⟩
  rw [Assigned, if_pos marker]
  refine ⟨_,(Text.splitOn_two _ '=').mpr ⟨by simp [render],name,value⟩, .inl ⟨val.toUInt64, ?_, ?_⟩⟩
  · simpa [Vive.Surface.number.decimal, plain] using word_rendered fits
  · simp [Nat.mod_eq_of_lt fits]

theorem Reads.canonical (h : Reads xs start raw ys stop) :
    Reads xs start ((ys.drop xs.length).map render) ys stop := by
  induction h with
  | done => simpa using Reads.done
  | @member _ start k i xs _ _ _ _ fresh rest ih =>
    have next := Reads.member (assigned_rendered (next := start) fresh.1 fresh.2.2.1) fresh ih
    obtain ⟨more,eq,_⟩ := rest.retains
    simpa [eq,List.drop_append] using next

theorem Numbered.canonical (h : Numbered raw xs) : Numbered (xs.map render) xs := by
  obtain ⟨nonempty,stop,parsed⟩ := h
  exact ⟨nonempty,stop,parsed.canonical⟩

end ViveProofs.Codes
