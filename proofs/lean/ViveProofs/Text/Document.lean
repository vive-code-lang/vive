-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Document.Site
import ViveProofs.Grammar.Lexer.Locations

/-! Source coordinates returned by either lexer index the original
    token text. An authored span includes all intervening characters
    up to the end of its last token. -/

namespace ViveProofs.Text.Document

open Vive.Surface
open Authoring (Document)

open Grammar.Lexer (Located LocatedStream lex_located lexMixed_located)

structure TokenAt (text : String) (t : Token) (i : Nat) : Prop where
  point : At text t.toSite i
  bound : i + t.text.length ≤ text.length
  spelling : fragment text i (i + t.text.length) = t.text

theorem token {text : String} (read : Located mode (.atPosition 1 1) text.toList t) :
    ∃ i, TokenAt text t i := by
  obtain ⟨pre,c,cs,rest,seen,_,best,eq⟩ := read
  have parts : text.toList = pre ++ t.text.toList ++ rest := by rw [seen.split,best.split,List.append_assoc]
  have loc : t.toSite = here pre := congrArg Token.toSite eq
  have size : text.length = pre.length + t.text.length + rest.length := by
    change text.toList.length = pre.length + t.text.toList.length + rest.length
    rw [parts,List.length_append,List.length_append]
  refine ⟨pre.length,?_,by omega,fragment_of_parts parts⟩
  rw [loc,← at_iff]
  exact position_of_parts seen.split (by simp)

theorem stream {text : String} (h : LocatedStream mode (.atPosition 1 1) text.toList ts) (mem : t ∈ ts)
    (real : t.text ≠ "<eof>") : ∃ i, TokenAt text t i := by
  obtain ⟨body,rfl,found⟩ := h
  rcases List.mem_append.mp mem with m | m
  · exact token (found _ m)
  · exact (real (by rw [List.mem_singleton.mp m]; rfl)).elim

theorem lex_token (ok : lex path text 1 = .ok ts) (mem : t ∈ ts) (real : t.text ≠ "<eof>") :
    ∃ i, TokenAt text t i := stream (lex_located ok) (Array.mem_toList.mpr mem) real

theorem mixed_token (ok : lexMixed path text 1 = .ok ts) (mem : t ∈ ts) (real : t.text ≠ "<eof>") :
    ∃ i, TokenAt text t i := stream (lexMixed_located ok) (Array.mem_toList.mpr mem) real

theorem TokenAt.stop (tokenAt : TokenAt text t i) :
    width (text.toList.take (i+t.text.length)) = width (text.toList.take i) + t.text.utf8ByteSize := by
  have tok := tokenAt.spelling
  unfold fragment at tok
  rw [Nat.add_sub_cancel_left] at tok
  have bytes := congrArg String.utf8ByteSize tok
  rw [List.take_add,width_append,← bytes]
  rfl

theorem Indexed.stop (indexed_ : Indexed text doc) (at_ : TokenAt text t i) :
    doc.atSite t.toSite + t.text = doc.byteOffset (i+t.text.length) := by
  rw [indexed_.atSite at_.point,indexed_.byteOffset at_.bound,at_.stop]
  rfl

theorem Indexed.slice (h : Indexed text doc) (a : TokenAt text x i) (b : TokenAt text y j) (arr : i ≤ j) :
    doc.slice (x,y) = fragment text i (j+y.text.length) := by
  unfold Authoring.Document.slice
  rw [h.stop b,h.atSite a.point,← h.byteOffset (Nat.le_of_lt a.point.1)]
  exact h.extract (by omega) b.bound

end ViveProofs.Text.Document
