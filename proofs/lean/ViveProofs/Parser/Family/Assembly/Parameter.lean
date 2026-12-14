-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Render
import ViveProofs.Diagnostics.Substitution.Tokens
import ViveProofs.Parser.Family.Assembly.Hole

/-! Match the production UTF-8 cursor to the scalar placeholder
    grammar, with the exact byte offset after its closing brace. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.Assembly (parameter?)
open Diagnostics.Substitution (word)
open Grammar.Lexer (identifier)
open Text (Suffix width)

namespace Assembly

private theorem closing (input : Suffix s pos more) : s.get ⟨pos⟩ = '}' ↔ more.head? = some '}' := by
  rw [input.get]
  cases more <;> simp

def endAt (pos : Nat) (name : String) : String × String.Pos := (name,⟨pos + width (braces name)⟩)

theorem parameter_eq (input : Suffix s i xs) : parameter? s ⟨i⟩ = (probe xs).map (endAt i) := by
  cases xs with
  | nil =>
    have no : s.get ⟨i⟩ ≠ '{' := by rw [input.get]; decide
    simp [parameter?,no,probe]
  | cons c cs =>
    rw [parameter?,input.char]
    by_cases brace : c = '{'
    · subst c
      let pre := cs.takeWhile identifier
      let rem := cs.dropWhile identifier
      have field : Suffix s (i+'{'.utf8Size) (pre++rem) := by simpa [pre,rem] using input.tail
      have next_ : s.next ⟨i⟩ = ⟨i + '{'.utf8Size⟩ := String.Pos.ext input.next
      have end_ := word input
      change Vive.Surface.Frame.Substitution.nameAfter s ⟨i⟩ = ⟨i+'{'.utf8Size + width pre⟩ at end_
      simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,next_,end_,field.extract]
      rw [Grammar.Lexer.valid_head input.tail]
      change (if s.get ⟨i+'{'.utf8Size + width pre⟩ == '}' && Vive.Identifier.valid (String.mk pre) then _ else _) =
        (if ('{' == '{' && rem.head? == some '}') && Vive.Identifier.valid (String.mk pre) then some (String.mk pre) else none).map _
      simp only [beq_self_eq_true,Bool.true_and,Bool.and_eq_true,beq_iff_eq,←closing field.advance]
      split
      next h =>
        rw [String.next,h.1]
        simp [endAt,braces,Nat.add_assoc]
      next => rfl
    · simp [brace,probe]

theorem parameter_iff (input : Suffix s i xs) :
    parameter? s ⟨i⟩ = some (n,stop) ↔ ∃ rest, Hole xs n rest ∧ stop = (endAt i n).2 := by
  rw [parameter_eq input]
  constructor
  · intro h
    cases got : probe xs with
    | none => simp [got] at h
    | some name =>
      obtain ⟨tail,same⟩ := probe_iff.mp got
      simp only [got,Option.map,Option.some.injEq,endAt,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨tail,same,rfl⟩
  · rintro ⟨rest,shape,rfl⟩
    rw [probe_iff.mpr ⟨rest,shape⟩]; rfl

end Assembly

end ViveProofs.Parser.Family
