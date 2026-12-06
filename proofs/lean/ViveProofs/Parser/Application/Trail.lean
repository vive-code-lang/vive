-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Application
import ViveProofs.Grammar.Angles
import ViveProofs.Grammar.Lexer.Classes

/-! The application lookahead over its exact raw token slice. A double
    closer supplies two adjacent marks to the nested groups. -/
namespace ViveProofs.Parser.Applications
open Vive.Surface
open Grammar.Angles (Mark)

open Grammar.Lexical (vocabulary)

def slice (ts : Array Token) (start stop : Nat) := (ts.toList.drop start).take (stop - start)

theorem slice_cons (ts : Array Token) (here : start < ts.size) (nonempty : start < stop) :
    slice ts start stop = ts[start] :: slice ts (start+1) stop := by
  unfold slice
  rw [List.drop_eq_getElem_cons (show start < ts.toList.length by simpa), show stop-start = (stop-(start+1))+1 by omega]
  simp

/-- Each type argument starts with a part after its opener or comma. -/
def Separated (xs : List Token) :=
  ∀ a b : Token, [a,b] <:+: xs → a.text ∈ ["<",","] → b.text ∉ [",",">",">>"]

theorem Separated.tail (h : Separated (x :: xs)) : Separated xs := by
  rintro a b ⟨left,right,eq⟩
  exact h _ _ ⟨x :: left,right,congrArg (x :: ·) eq⟩

/-- Numeric pieces in a type argument have a complete numeric spelling. -/
def Numbers (xs : List Token) := ∀ t ∈ xs, t.text.front.isDigit → vocabulary.token "INT" t ∨ vocabulary.token "FLOAT" t

theorem Numbers.located (stream : Grammar.Lexer.LocatedStream mode site src ts) : Numbers ts := by
  intro t member start
  rcases stream.member member with eof | lexeme
  · rw [eof] at start
    contradiction
  · rw [Grammar.Lexical.int_iff, Grammar.Lexical.float_iff]
    cases t with
    | mk site text =>
      rcases text with ⟨_ | ⟨c,cs⟩⟩
      · exact (Grammar.Lexer.Lexeme.not_nil lexeme).elim
      · have digit : c.isDigit := start
        cases lexeme.as_number (.inl (by simpa [Char.isDigit] using digit)) with
        | integer h => exact .inl h
        | float h => exact .inr h

theorem Numbers.slice (h : Numbers ts.toList) : Numbers (slice ts p stop) :=
  fun t m => h t (List.mem_of_mem_drop (List.mem_of_mem_take m))

private inductive Trail : Token → Nat → List Token → Prop
  | done : Trail prev 0 []
  | next (inside : d > 0) (step : Depth prev.text t.text d k) (tail : Trail t k xs) : Trail prev d (t :: xs)

private theorem Look.trail (h : Look ts p d stop) (live : d > 0) :
    Trail (ts[p-1]'(by have := h.extent; omega)) d (slice ts p stop) := by
  induction h with
  | close i step _ =>
    rw [slice_cons _ i (by omega)]
    exact .next live step (by simp [slice]; exact .done)
  | next i step later ih =>
    have more := later.extent.1
    rw [slice_cons _ i (by omega)]
    exact .next live step (ih (by omega))

def emit (t : Token) := if t.text = ">>" then [Mark.first t, .second t] else [.raw t]

def marks (tokens : List Token) := tokens.flatMap emit

theorem expanded (ts : List Token) : Grammar.Angles.Expansion ts (marks ts) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    change Grammar.Angles.Expansion _ (emit t ++ marks ts)
    unfold emit
    split
    · exact .split (by assumption) ih
    · exact .keep ih

def Data (t : Token) := vocabulary.token "CORE-NAME" t ∨ vocabulary.token "INT" t ∨ vocabulary.token "FLOAT" t ∨ t.text = "." ∨ t.text = "-"

/-- The remaining marked tokens while inside a group. A close or
    comma requires that the current word already has a part. Ending
    a nested group supplies that part to the surrounding word. -/
inductive TrailParts : Nat → Bool → List Mark → Prop
  | done : TrailParts 0 ready []
  | start (start : t.text = "<") (next : TrailParts (d+2) false xs) :
      TrailParts (d+1) ready (.raw t :: xs)
  | comma (comma : t.text = ",") (next : TrailParts (d+1) false xs) :
      TrailParts (d+1) true (.raw t :: xs)
  | borrow (amp : t.text = "&") (next : TrailParts (d+1) true xs) : TrailParts (d+1) false (.raw t :: xs)
  | atom (value : Data t) (next : TrailParts (d+1) true xs) : TrailParts (d+1) ready (.raw t :: xs)
  | close (end_ : m.token.text = ">") (next : TrailParts d true xs) : TrailParts (d+1) true (m :: xs)

private def ready (t : Token) := decide (t.text ∉ ["<",","])

private theorem data_of (h : piece t.text) (noncomma : t.text ≠ ",")
    (number : t.text.front.isDigit → vocabulary.token "INT" t ∨ vocabulary.token "FLOAT" t) : Data t := by
  rcases h with name | digit | mark
  · left
    rw [Grammar.Lexical.core_name_iff]
    left
    exact Grammar.Lexer.name_hyphen ((Grammar.Lexical.name_iff _).mp name)
  · exact .inr ((number digit).imp_right .inl)
  · exact .inr (.inr (.inr (by simpa [noncomma] using mark)))

private theorem Trail.parts (h : Trail prev d ts) (sep : Separated (prev :: ts)) (valid : Numbers ts) :
    TrailParts d (ready prev) (marks ts) := by
  induction h with
  | done => exact .done
  | @next d k t xs prev live move rest ih =>
    have next := ih sep.tail (List.forall_mem_cons.mp valid).2
    have before (close : t.text ∈ [",",">",">>"]) : ready prev = true :=
      decide_eq_true (fun no => sep _ _ ⟨[],xs,rfl⟩ no close)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt live)
    change TrailParts (n+1) (ready prev) (emit t ++ marks xs)
    unfold Depth at move
    split at move
    · rename_i left
      subst k
      simp [ready, left] at next
      simp only [emit, left, if_neg (by decide : ¬ "<" = ">>")]
      exact .start left next
    · rename_i close
      have same : n = k := by omega
      subst n
      rw [before (by simp [close])]
      simp [ready, close] at next
      simp [emit,close]
      exact .close close next
    · rename_i amp
      obtain ⟨prior,rfl⟩ := move
      simp only [ready,prior,not_true_eq_false,decide_false]
      simp [ready,amp] at next
      simp [emit,amp]
      exact .borrow amp next
    · rename_i close
      have size : n = k + 1 := by omega
      subst n
      rw [before (by simp [close])]
      simp [ready, close] at next
      simp [emit,close]
      exact .close rfl (.close rfl next)
    · rename_i noOpen noClose noAmp noPair
      obtain ⟨part,rfl⟩ := move
      rw [emit, if_neg noPair]
      by_cases comma : t.text = ","
      · rw [before (by simp [comma])]
        simp [ready,comma] at next
        exact .comma comma next
      · have ne : t.text ≠ "<" := by assumption
        simp [ready,ne,comma] at next
        exact .atom (data_of part comma (valid _ (by simp))) next

theorem Candidate.trail (h : Candidate s stop) (sep : Separated (slice s.tokens s.pos stop))
    (numbers : Numbers (slice s.tokens s.pos stop)) :
    ∃ start tail, marks (slice s.tokens s.pos stop) = .raw start :: tail ∧
      start.text = "<" ∧ TrailParts 1 false tail := by
  have call := h.call
  have live : s.pos < s.tokens.size := by omega
  have begin_ : s.tokens[s.pos].text = "<" := by simpa [token,live] using h.2.1
  rw [slice_cons _ live call.1] at sep numbers ⊢
  have walk := (h.2.2.trail (by decide)).parts sep (List.forall_mem_cons.mp numbers).2
  simp [ready,begin_] at walk
  refine ⟨s.tokens[s.pos],_,?_,begin_,walk⟩
  simp [marks,emit,begin_]

end ViveProofs.Parser.Applications
