-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Suffix

/-! Nullary alternatives use the bare name. Parentheses introduce a
    nonempty list of payload binders. Each match arm retains its tag
    and arrow at the original source locations. -/

namespace ViveProofs.Parser
open Vive.Surface
open Vive.Surface.Parser (patternPayloads closeBlock primary)
open Pass.Recursion (loop)
open scoped Pass.Recursion

inductive Binder (names : Array Token) (s : Cursor) : ForInStep (Array Token) → Cursor → Prop
  | done (end_ : (token s).text ≠ ",") : Binder names s (.done names) s
  | more (comma : (token s).text = ",") (next : Named (advance s) (token (advance s)).text) :
      Binder names s (.yield (names.push (token (advance s)))) (advance (advance s))

inductive Payloads (s : Cursor) : Array Token → Cursor → Prop
  | absent (bare : (token s).text ≠ "(") : Payloads s #[] s
  | names (left : (token s).text = "(") (nonempty : (token (advance s)).text ≠ ")")
      (first : Named (advance s) (token (advance s)).text)
      (rest : Steps Binder #[token (advance s)] (advance (advance s)) names t)
      (right : (token t).text = ")") : Payloads s names (advance t)

private theorem payloads :
    ∃ step : Array Token → Parse (ForInStep (Array Token)),
      (patternPayloads = (do
        unless ← accept "(" do return #[]
        if (← peek).text == ")" then syntaxError (← peek) "nullary patterns use the bare alternative name, without parentheses"
        let names ← loop step #[← identifier]
        expect ")"
        return names)) ∧
      (∀ names s out t, Reads (step names) s out t ↔ Binder names s out t) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · unfold patternPayloads
    simp only [forIn_eq]
    exact rfl
  · intro xs s out t
    simp only [accept_bind, reads_bind, reads_pure, reads_identifier, pure_bind,
      and_assoc, exists_and_left, exists_eq_left']
    simp [and_assoc, exists_and_left]
    constructor
    · rintro (⟨end_,rfl,rfl⟩ | ⟨comma,name,rfl,rfl⟩)
      · exact .done end_
      · exact .more comma name
    · intro h
      cases h with
      | more comma name => exact .inr ⟨comma,name,rfl,rfl⟩
      | done end_ => exact .inl ⟨end_,rfl,rfl⟩

theorem payloads_iff : Reads patternPayloads s names t ↔ Payloads s names t := by
  obtain ⟨step, eq, rule⟩ := payloads
  rw [eq, accept_bind]
  simp only [reads_bind, reads_pure, reads_identifier, reads_ite, reads_peek, reads_syntaxError,
    reads_expect, pure_bind, and_assoc, exists_and_left, exists_eq_left', loop_iff, Steps.congr rule]
  simp [and_assoc, exists_and_left]
  constructor
  · rintro (⟨left,nonempty,first,_,_,rest,right,rfl,rfl⟩ | ⟨bare,rfl,rfl⟩)
    · exact .names left nonempty first rest right
    · exact .absent bare
  · intro h
    cases h with
    | absent bare => exact .inr ⟨bare,rfl,rfl⟩
    | names left nonempty first rest right => exact .inl ⟨left,nonempty,first,_,_,rest,right,rfl,rfl⟩

def InBlock (s : Cursor) : Prop :=
  (token s).text ∉ ["}", "<eof>", "module", "import", "pub", "domain", "sum", "resource"] ∧
  ¬ ((token s).text = "core" ∧ (token s 1).text = "{")

theorem closes : Reads (closeBlock opening) s true t ↔ (token s).text = "}" ∧ advance s = t := by
  unfold closeBlock
  simp only [reads_bind, reads_ite, reads_peek, reads_peekAt, reads_syntaxError, reads_pure,
    and_assoc, exists_and_left, exists_eq_left']
  by_cases h : (token s).text = "}" <;> simp_all

theorem continues : Reads (closeBlock opening) s false t ↔ InBlock s ∧ s = t := by
  unfold closeBlock
  simp only [reads_bind, reads_ite, reads_peek, reads_peekAt, reads_syntaxError, reads_pure,
    and_assoc, exists_and_left, exists_eq_left']
  simp [InBlock, and_assoc, and_comm, and_left_comm]

abbrev MatchArm := Token × Array Token × Token × Expr

inductive ValueArm (child : ExprRule) (arms : Array MatchArm) (s : Cursor) :
    ForInStep (Array MatchArm) → Cursor → Prop
  | done (close : (token s).text = "}") : ValueArm child arms s (.done arms) (advance s)
  | arm (continues_ : InBlock s) (tag : Named s (token s).text) (payloads : Payloads (advance s) names u)
      (arrow : (token u).text = "=>") (body : child 1 (advance u) e v) (semi : (token v).text = ";") :
      ValueArm child arms s (.yield (arms.push (token s, names, token u, e))) (advance v)

def MatchValue (child : ExprRule) (s : Cursor) (e : Expr) (t : Cursor) : Prop :=
  ∃ value u arms, child 1 (advance s) value u ∧ (token u).text = "{" ∧
    Steps (ValueArm child) #[] (advance u) arms t ∧ e = .matchValue (token s) value arms

theorem Binder.framed (xs) : Framed (Binder xs) := by
  intro s x t h
  cases h with
  | done _ => exact .refl
  | more _ _ => exact Span.advance.trans .advance

theorem Payloads.span (p : Payloads s xs t) : Span s t := by
  cases p with
  | absent _ => exact .refl
  | names _ _ _ items _ =>
    have middle := (Lifts.steps (lo := s) (hi := s) (fun a => Lifts.id (p := Binder a) (Binder.framed a)) items).span
    exact ((Span.advance.trans .advance).trans middle).trans .advance

theorem Lifts.arm {child other : ExprRule} (f : Lifts (child 1) (other 1) lo hi) (arms) :
    Lifts (ValueArm child arms) (ValueArm other arms) lo hi := by
  intro s x t h
  cases h with
  | done close => exact .known .advance (.done close)
  | arm ok tag payload arrow val semi =>
    exact (((f val).before ((Span.advance.trans payload.span).trans .advance)).after .advance).map
      fun v => .arm ok tag payload arrow v semi

theorem Lifts.matchValue {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) :
    Lifts (MatchValue child) (MatchValue other) lo hi := by
  rintro s e t ⟨x, u, arms, val, bracket, body, same⟩
  exact (((f val).after .advance).seq (steps f.arm body)
    fun v b => ⟨x, u, arms, v, bracket, b, same⟩).lead

private theorem matcher :
    ∃ step : Token → Array MatchArm → Parse (ForInStep (Array MatchArm)),
      (∀ tok, primary tok false "match" = (do
        discard take
        let value ← expression
        let opening ← peek
        expect "{"
        let arms ← loop (step opening) #[]
        pure (.matchValue tok value arms))) ∧
      (∀ op arms s out t, Reads (step op arms) s out t ↔ ValueArm ReadExpr arms s out t) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · intro tok
    rw [primary]
    simp only [forIn_eq, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact rfl
  · intro op arms s out t
    simp only [reads_bind, reads_ite, reads_identifier, reads_take, payloads_iff, reads_expect,
      reads_syntaxError, reads_pure, and_assoc, exists_and_left, exists_eq_left']
    simp [closes, continues, and_assoc, exists_and_left]
    constructor
    · rintro (⟨guard,tag,_,_,names,arrow,_,_,body,semi,rfl,rfl⟩ | ⟨close,rfl,rfl⟩)
      · exact .arm guard tag names arrow body semi
      · exact .done close
    · intro h
      cases h with
      | done close => exact .inr ⟨close,rfl,rfl⟩
      | arm guard tag names arrow body semi =>
          exact .inl ⟨guard,tag,_,_,names,arrow,_,_,body,semi,rfl,rfl⟩

theorem matchValue_iff : Reads (primary (token s) false "match") s e t ↔ MatchValue ReadExpr s e t := by
  obtain ⟨step, eq, rule⟩ := matcher
  rw [eq]
  simp only [reads_bind, reads_pure, reads_discard, reads_take, reads_expect, reads_peek, loop_iff,
    and_assoc, exists_and_left, exists_eq_left', Steps.congr (rule _)]
  simp [MatchValue, ReadExpr, and_assoc, exists_and_left, eq_comm]

end ViveProofs.Parser
