-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Application
import ViveProofs.Grammar.Angles
import ViveProofs.Grammar.Lexer.Classes

/-! The application lookahead over the retained argument spellings. A double
    closer supplies two adjacent marks to the nested groups. -/
namespace ViveProofs.Parser.Applications
open Vive.Surface
open Grammar.Angles (Mark)

open Grammar.Lexical (vocabulary)

/-- Each type argument starts with a part after its opener or comma. -/
def Separated (xs : List Token) :=
  ∀ a b : Token, [a,b] <:+: xs → a.text ∈ ["<",","] → b.text ∉ [",",">",">>"]

theorem Separated.tail (h : Separated (x :: xs)) : Separated xs := by
  rintro a b ⟨left,right,eq⟩
  exact h _ _ ⟨x :: left,right,congrArg (x :: ·) eq⟩

open Grammar.Lexer in
private theorem minusTail (h : Lexeme ('-' :: cs)) :
    cs = [] ∨ cs = ['%'] ∨ cs = ['>'] := by
  cases h with
  | name n => exact False.elim ((by unfold Grammar.Lexical.Initial; decide : ¬Grammar.Lexical.Initial '-') n.1)
  | number n => exact False.elim ((by decide : ¬Digit none '-') n.first)
  | quoted q _ => exact False.elim ((by decide : ¬Quote '-') q)
  | punctuation p =>
    cases p with
    | one _ => simp
    | two hit => simp [doubles] at hit; simpa using hit
    | three hit => simp [shift] at hit

theorem noNegativeCell (word : String) (h : word = "<eof>" ∨ Grammar.Lexer.Lexeme word.toList) :
    negativeCell word = false := by
  unfold negativeCell
  rcases h with eq | h
  · rw [eq]; decide
  cases word with | mk cs =>
    cases cs with
    | nil => decide
    | cons c tail =>
      by_cases neg : c = '-'
      · subst c
        rcases minusTail h with rfl | rfl | rfl <;> decide
      · change (c == '-' && _) = false
        simp [neg]

/-- Numeric pieces in a type argument have a complete numeric spelling. -/
def Numbers (xs : List Token) := ∀ t ∈ xs, (t.text.front.isDigit ∨ negativeCell t.text) → vocabulary.token "INT" t ∨ vocabulary.token "FLOAT" t

theorem Numbers.located (stream : Grammar.Lexer.LocatedStream site src ts) : Numbers ts := by
  intro t member start
  simp only [noNegativeCell t.text (stream.member member),Bool.false_eq_true,or_false] at start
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

private inductive Trail : Token → Nat → Nat → List Token → Prop
  | done : Trail prev 0 0 []
  | next (inside : d > 0) (step : Depth prev.text t.text d k count)
      (tail : Trail t k (Parser.countAfter count t.text) xs) : Trail prev d count (t :: xs)

private theorem closed (step : Depth prior w d 0 count) (live : d > 0) :
    Parser.countAfter count w = 0 := by
  cases count
  · by_cases bracket : w = "["
    · simp [Depth,bracket] at step
      omega
    by_cases parens : w = "("
    · simp [Depth,parens] at step
      omega
    · simp [Parser.countAfter,bracket,parens]
  · simp [Depth] at step
    omega

private theorem Look.trail (h : Look ts p d count stop) (live : d > 0) :
    Trail (ts[p-1]'(by have := h.extent; omega)).operandName d count (spellings ts p stop) := by
  induction h with
  | close i step _ =>
    rw [spellings_cons _ i (by omega)]
    exact .next live step.1 (by rw [closed step.1 live]; simp [spellings,slice]; exact .done)
  | next i step later ih =>
    have more := later.extent.1
    rw [spellings_cons _ i (by omega)]
    exact .next live step.1 (ih (by omega))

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

def Data (t : Token) :=
  vocabulary.token "CORE-NAME" t ∨ vocabulary.token "INT" t ∨ vocabulary.token "FLOAT" t ∨ t.text ∈ punctuation

/-- The unmatched open parentheses must close before the bracket. -/
inductive CountParts : Nat → List Token → Prop
  | done : CountParts 0 []
  | atom (item : Data t) (next : CountParts n ws) : CountParts n (t :: ws)
  | left (begin_ : t.text = "(") (next : CountParts (n+1) ws) : CountParts n (t :: ws)
  | right (end_ : t.text = ")") (next : CountParts n ws) : CountParts (n+1) (t :: ws)

inductive Digits : List Token → Prop
  | plain (number : vocabulary.token "INT" t) : Digits [t]
  | negative (minus : sign.text = "-") (number : vocabulary.token "INT" t) : Digits [sign,t]

private def Following (prior : String) (xs : List Token) :=
  if prior = "(" then Digits xs
  else if prior = "-" then ∃ t, xs = [t] ∧ vocabulary.token "INT" t
  else xs = []

@[simp] private theorem punctuation_untyped (h : text ∈ ["<",">",">>",",","&","]",")"]) :
    (Intrinsic.integer? text).isSome = false := by
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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
  | typed (kind : (Intrinsic.integer? ty.text).isSome) (left : t.text = "(")
      (value : Digits ws) (finish : right.text = ")") (next : TrailParts (d+1) true tail) :
      TrailParts (d+1) ready (.raw ty :: .raw t :: List.map Mark.raw ws ++ .raw right :: tail)
  | dimension (start : t.text = "[") (data : CountParts 0 ws) (finish : right.text = "]")
      (next : TrailParts (d+1) true tail) :
      TrailParts (d+1) ready (.raw t :: List.map Mark.raw ws ++ .raw right :: tail)
  | close (end_ : m.token.text = ">") (next : TrailParts d true xs) : TrailParts (d+1) true (m :: xs)

private def ready (t : Token) := decide (t.text ∉ ["<",","])

private theorem data_of (h : Vive.Identifier.valid (Vive.Source.memberName t.text) true ∨ t.text.front.isDigit ∨ negativeCell t.text ∨ t.text ∈ punctuation)
    (number : (t.text.front.isDigit ∨ negativeCell t.text) → vocabulary.token "INT" t ∨ vocabulary.token "FLOAT" t) : Data t := by
  rcases h with name | digit | sign | mark
  · left
    rw [Grammar.Lexical.core_name_iff]
    exact Grammar.Lexical.physical_member ((Grammar.Lexical.name_iff _ true).mp name)
  · exact .inr ((number (.inl digit)).imp_right .inl)
  · exact .inr ((number (.inr sign)).imp_right .inl)
  · exact .inr (.inr (.inr mark))

/-- A typed literal starts at the preceding primitive. Its complete
    part is available one step earlier than the opening parenthesis. -/
private def Pending (d : Nat) (prev : Token) (count : Nat) (ms : List Mark) :=
  if count > 0 then
    ∃ (ws : List Token) (right : Token) (tail : List Mark), ms = ws.map Mark.raw ++ .raw right :: tail ∧
      (if count = 1 then Following prev.text ws else CountParts (count-2) ws) ∧
      right.text = (if count = 1 then ")" else "]") ∧ TrailParts d true tail
  else TrailParts d (ready prev) ms ∨
    (Intrinsic.integer? prev.text).isSome ∧ ∀ r, TrailParts d r (.raw prev :: ms)

private theorem Trail.parts (h : Trail prev d count ts) (sep : Separated (prev :: ts)) (valid : Numbers ts) :
    Pending d prev count (marks ts) := by
  induction h with
  | done => exact .inl TrailParts.done
  | @next d k count t xs prev live move rest ih =>
    have next := ih sep.tail (List.forall_mem_cons.mp valid).2
    have before (close : t.text ∈ [",",">",">>"]) : ready prev = true :=
      decide_eq_true (fun no => sep _ _ ⟨[],xs,rfl⟩ no close)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt live)
    change Pending (n+1) prev count (emit t ++ marks xs)
    cases count
    case succ level =>
      simp only [Depth,Nat.succ_pos,if_true] at move
      obtain ⟨atom,rfl⟩ := move
      have single : t.text ≠ ">>" := fun eq => noAngle (by simp) (eq ▸ atom)
      simp only [Pending,Nat.succ_pos,if_true,emit,if_neg single,List.singleton_append]
      cases level with
      | zero =>
        simp only [countPiece,if_true] at atom
        split at atom
        · rename_i head
          rcases atom with ⟨start,minus⟩ | num
          · simp [Pending,Parser.countAfter,Following,minus] at next
            obtain ⟨ws,right,tail,shape,⟨v,rfl,value⟩,close,more⟩ := next
            exact ⟨[t,v],right,tail,by simp [shape],by simp [Following,start]; exact .negative minus value,close,more⟩
          have ne (s : String) (bad : ¬ Grammar.Lexer.Digit none (s.toList.headD ' ')) : t.text ≠ s := by
            intro h; rw [h,no_number bad] at num; contradiction
          simp [Pending,Parser.countAfter,Following,ne "(" (by decide),ne ")" (by decide),
            ne "-" (by decide),ne "]" (by decide)] at next
          obtain ⟨_,right,tail,shape,rfl,close,more⟩ := next
          have value : vocabulary.token "INT" t := num
          refine ⟨[t],right,tail,by simp [shape],?_,close,more⟩
          rcases head with start | minus
          · simp only [Following,start,if_true]; exact .plain value
          · simp [Following,minus,value]
        · rename_i other
          simp [Pending,Parser.countAfter,ready,atom] at next
          exact ⟨[],t,_,rfl,by simp [Following,not_or.mp other],atom,next⟩
      | succ level =>
        simp
        by_cases finish : t.text = "]"
        · have zero : level = 0 := by simpa [countPiece,finish] using atom
          subst level
          simp [Pending,Parser.countAfter,ready,finish] at next
          exact ⟨[],t,_,rfl,.done,finish,next⟩
        by_cases begin_ : t.text = "("
        · simp [Pending,Parser.countAfter,begin_] at next
          obtain ⟨ws,right,tail,shape,pieces,last,after_⟩ := next
          exact ⟨t :: ws,right,tail,by simp [shape],.left begin_ pieces,last,after_⟩
        by_cases end_ : t.text = ")"
        · have positive : level > 0 := by simpa [countPiece,end_] using atom
          obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
          simp [Pending,Parser.countAfter,end_] at next
          obtain ⟨ws,right,tail,shape,pieces,last,after_⟩ := next
          exact ⟨t :: ws,right,tail,by simp [shape],.right end_ pieces,last,after_⟩
        simp [Pending,Parser.countAfter,begin_,end_,finish] at next
        obtain ⟨ws,right,tail,shape,pieces,last,after_⟩ := next
        have item : Data t := data_of (by simpa [countPiece,begin_,end_,finish] using atom) (valid _ (by simp))
        exact ⟨t :: ws,right,tail,by simp [shape],.atom item pieces,last,after_⟩
    simp only [Pending,Nat.lt_irrefl,if_false]
    simp only [Depth,Nat.lt_irrefl,if_false] at move
    split at move
    · rename_i left
      left
      subst k
      simp [Pending,Parser.countAfter,ready,left] at next
      simp only [emit, left, if_neg (by decide : ¬ "<" = ">>")]
      exact .start left next
    · rename_i close
      left
      have same : n = k := by omega
      subst n
      rw [before (by simp [close])]
      simp [Pending,Parser.countAfter,ready,close] at next
      simp [emit,close]
      exact .close close next
    · rename_i amp
      left
      obtain ⟨prior,rfl⟩ := move
      simp only [ready,prior,not_true_eq_false,decide_false]
      simp [Pending,Parser.countAfter,ready,amp] at next
      simp [emit,amp]
      exact .borrow amp next
    · rename_i minus
      left
      obtain ⟨_,rfl⟩ := move
      simp [Pending,Parser.countAfter,ready,minus,show (Intrinsic.integer? "-").isSome = false from rfl] at next
      simp [emit,minus]
      exact .atom (.inr (.inr (.inr (by simp [punctuation,minus])))) next
    · rename_i close
      left
      have size : n = k + 1 := by omega
      subst n
      rw [before (by simp [close])]
      simp [Pending,Parser.countAfter,ready,close] at next
      simp [emit,close]
      exact .close rfl (.close rfl next)
    · rename_i parens
      obtain ⟨⟨_,kind⟩,rfl⟩ := move
      simp [Pending,Parser.countAfter,parens,Following] at next
      obtain ⟨ws,right,tail,shape,pieces,last,after_⟩ := next
      simp only [emit, parens, if_neg (by decide : ¬ "(" = ">>")]
      rw [shape]
      exact .inr ⟨kind,fun _ => .typed kind parens pieces last after_⟩
    · rename_i noOpen noClose noAmp noPair noRound
      left
      obtain ⟨part,rfl⟩ := move
      rw [emit, if_neg noPair]
      by_cases comma : t.text = ","
      · rw [before (by simp [comma])]
        simp [Pending,Parser.countAfter,ready,comma] at next
        exact .comma comma next
      by_cases square : t.text = "["
      · simp [Pending,Parser.countAfter,square] at next
        obtain ⟨ws,right,tail,shape,pieces,last,after_⟩ := next
        rw [shape]
        exact .dimension square pieces last after_
      have ne : t.text ≠ "<" := by assumption
      have round : t.text ≠ "(" := by assumption
      have outside : (t.text == "(") = false := by simp [round]
      simp [Pending,Parser.countAfter,ready,ne,comma,square,outside] at next
      have item : Data t := data_of (by
        simp [piece,comma,square] at part
        rcases part with ok | ok | ok | ok <;> simp [punctuation,ok]) (valid _ (by simp))
      rcases next with tail | ⟨_,typed⟩
      · exact .atom item tail
      · cases ready prev <;> first | exact typed.1 | exact typed.2

theorem Candidate.trail (h : Candidate root s stop) (sep : Separated (spellings s.tokens s.pos stop))
    (numbers : Numbers (spellings s.tokens s.pos stop)) :
    ∃ start tail, marks (spellings s.tokens s.pos stop) = .raw start :: tail ∧
      start.text = "<" ∧ TrailParts 1 false tail := by
  have range := h.extent
  have live : s.pos < s.tokens.size := by omega
  have begin_ := h.opener live
  rw [spellings_cons _ live range.1] at sep numbers ⊢
  have walk := (h.2.2.trail (by decide)).parts sep (List.forall_mem_cons.mp numbers).2
  simp [ready,begin_,Pending] at walk
  refine ⟨s.tokens[s.pos].operandName,_,?_,begin_,walk⟩
  simp [marks,emit,begin_]

end ViveProofs.Parser.Applications
