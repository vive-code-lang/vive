-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Shapes

/-! Typed and signed row cells consume one integer value, including
    the parentheses around a value from an enclosing static row. -/
namespace ViveProofs.Parser.Family.Form
open Vive.Surface
open Grammar.Rule (ref literal)

private theorem integerType (valid : Schema g) (ok : (Frame.StaticWord.integer? (token s).text).isSome) :
    Syntax g primitive s (advance s) := by
  rcases ViveProofs.Surface.Intrinsic.integer_name.mp ok with word | size
  · exact (Syntax.literal word).left
  · have width : ("integer-type",literal (token s).text) ∈ numbers := by
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,size,rfl⟩))
    exact ((Syntax.literal rfl).grant (valid.forms _ _ (by simp [named,width]))).right

private theorem digits (h : number.value? (token s).text = some n) :
    Syntax g (.token "INT") s (advance s) :=
  Syntax.lexical ((Grammar.Lexical.integer_iff _).mpr ⟨n,(Grammar.Lexical.Integer.value_iff ..).mp h⟩)

private theorem negative (valid : Schema g) (sign : (token s).text = "-")
    (value : number.value? (token (advance s)).text = some n) :
    Syntax g rowNumber s (advance (advance s)) :=
  ((Syntax.literal sign).seq (digits value)).grant (valid.forms _ _ (by simp [named,numbers]))

private theorem typed (valid : Schema g) (width : (Frame.StaticWord.integer? (token s).text).isSome)
    (l : (token (advance s)).text = "(")
    (sign : Syntax g (.optional (literal "-")) (advance (advance s)) u)
    (value : number.value? (token u).text = some n) (r : (token (advance u)).text = ")") :
    Syntax g rowNumber s (advance (advance u)) := by
  have term := (sign.seq (digits value)).grant (valid.forms "signed-integer" _ (by simp [named,numbers]))
  have value := ((integerType valid width).seq ((Syntax.literal l).seq (term.seq (Syntax.literal r)))).grant
    (valid.forms "typed-integer" _ (by simp [named,numbers,paren]))
  exact value.grant (valid.forms _ _ (by simp [named,numbers]))

private theorem grouped (valid : Schema g) (l : (token s).text = "(")
    (term : Syntax g rowNumber (advance s) u) (r : (token u).text = ")") :
    Syntax g rowCell s (advance u) :=
  ((Syntax.literal l).seq (term.seq (Syntax.literal r))).grant (valid.forms _ _ (by simp [named,numbers,paren]))

private theorem bare (valid : Schema g) (term : Syntax g rowNumber s t) : Syntax g rowCell s t :=
  term.grant (valid.forms _ _ (by simp [named,numbers]))

theorem integerSyntax (valid : Schema g) (read : Frame.Family.numberCell? s = some c)
    (fit : NumberFits s c) : Syntax g (if (token s).text = "(" then rowCell else rowNumber) s {s with pos := s.pos+c.last+1} := by
  have at_i (i) : s.tokenAt (s.pos+i) = token s i := rfl
  simp only [Frame.Family.numberCell?,at_i] at read
  have eq (x y : String) : (x == y) = decide (x = y) := by by_cases h : x = y <;> simp [h]
  let after := fun n => {s with pos := s.pos+n}
  by_cases wrap : (token s).text = "("
  · simp only [if_pos wrap]
    by_cases minus : (token s 1).text = "-"
    · simp [bne,eq,wrap,minus,guard,Option.bind_eq_some] at read
      obtain ⟨_,_,⟨_,value,_⟩,r,rfl⟩ := read
      exact grouped valid wrap (negative valid minus value) r
    · by_cases sign : (token s 3).text = "-" <;>
        simp [bne,eq,wrap,minus,sign,guard,Option.bind_eq_some] at read <;>
        obtain ⟨l,_,_,⟨_,value,_⟩,r,close,rfl⟩ := read <;>
        obtain ⟨_,ty,_⟩ := fit 1 rfl <;>
        have width : (Frame.StaticWord.integer? (token s 1).text).isSome := by rw [ty]; rfl
      · exact grouped valid wrap (typed (s:=after 1) (u:=after 4) valid width l (Syntax.literal sign).present value r) close
      · exact grouped valid wrap (typed (s:=after 1) (u:=after 3) valid width l .absent value r) close
  · simp only [if_neg wrap]
    by_cases minus : (token s).text = "-"
    · simp [bne,eq,wrap,minus,guard,Option.bind_eq_some] at read
      obtain ⟨_,_,⟨_,value,_⟩,rfl⟩ := read
      exact negative valid minus value
    · by_cases sign : (token s 2).text = "-" <;>
        simp [bne,eq,wrap,minus,sign,guard,Option.bind_eq_some] at read <;>
        obtain ⟨l,_,_,⟨_,value,_⟩,r,rfl⟩ := read <;>
        obtain ⟨_,ty,_⟩ := fit 0 rfl <;>
        have width : (Frame.StaticWord.integer? (token s).text).isSome := by rw [ty]; rfl
      · exact typed (s:=s) (u:=after 3) valid width l (Syntax.literal sign).present value r
      · exact typed (s:=s) (u:=after 2) valid width l .absent value r

theorem integerCell (valid : Schema g) (read : Frame.Family.numberCell? s = some c)
    (fit : NumberFits s c) : Syntax g rowCell s {s with pos := s.pos+c.last+1} := by
  have number := integerSyntax valid read fit
  split at number
  · exact number
  · exact bare valid number

end ViveProofs.Parser.Family.Form
