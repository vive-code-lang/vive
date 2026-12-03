-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operands.Procedure
import ViveProofs.Parser.Operands.Rendering
import ViveProofs.Grammar.Lexer.Locations

/-! Compound operand reads from actual Surface token streams. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

open Grammar.Lexer (Located LocatedStream)

theorem Ended.of_back (eof : s.tokens.back?.map (·.text) = some "<eof>") (live : s.pos < s.tokens.size) :
    Ended (input s) := by
  obtain ⟨last,found,eq⟩ := Option.map_eq_some.mp eof
  have e : (input s).getLast? = some last := by
    rw [input, List.getLast?_drop, if_neg (by simpa using (Nat.not_le.mpr live)), Array.getLast?_toList, found]
  exact ⟨last, List.mem_of_getLast? e, eq⟩

theorem Walk.located (w : Walk stops stack xs last) (stream : LocatedStream mode site src s.tokens.toList)
    (split : input s = xs ++ rest) : ∀ x ∈ xs, Located mode site src x := by
  obtain ⟨body,eq,located⟩ := stream
  intro x inside
  have seen : x ∈ input s := by rw [split]; exact List.mem_append.mpr (.inl inside)
  have full : x ∈ s.tokens.toList := List.mem_of_mem_drop seen
  rw [eq, List.mem_append] at full
  rcases full with member | marker
  · exact located x member
  · rw [List.mem_singleton] at marker
    subst x
    exact (w.no_eof _ inside rfl).elim

/-- For the actual mixed lexer, the word has a nonempty prefix of
    original, maximal, located tokens and their exact rendered spelling.
    The complete suffix remains available at the returned position. -/
theorem mixed_word_iff (scanned : lexMixed s.path src line = .ok s.tokens) (live : s.pos < s.tokens.size) :
    Reads (Frame.parseWord stops) s text t ↔
      ∃ xs next rest, input s = xs ++ next :: rest ∧ Compound stops xs next ∧
        text.toList = xs.flatMap spelling ∧ t = forward s xs.length ∧
        ∀ x ∈ xs, Located true (.atPosition line 1) src.toList x := by
  have stream := Grammar.Lexer.lexMixed_located scanned
  rw [word_iff (Ended.of_back stream.back live)]
  constructor
  · rintro ⟨xs,next,rest,eq,valid,rfl,rfl⟩
    exact ⟨xs,next,rest,eq,valid,render_eq xs,rfl,valid.2.1.located stream eq⟩
  · rintro ⟨xs,next,rest,eq,valid,text,rfl,_⟩
    exact ⟨xs,next,rest,eq,valid,String.ext ((render_eq xs).trans text.symm),rfl⟩

end ViveProofs.Parser.Operands
