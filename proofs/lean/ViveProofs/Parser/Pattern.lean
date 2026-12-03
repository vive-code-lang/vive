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

inductive Item (read : ReadRule α) (xs : Array α) (s : Cursor) : ForInStep (Array α) → Cursor → Prop
  | done (close : (token s).text = "}") : Item read xs s (.done xs) (advance s)
  | add (more : InBlock s) (value : read s x t) : Item read xs s (.yield (xs.push x)) t

def Braces (read : ReadRule α) (s : Cursor) (xs : Array α) (t : Cursor) : Prop :=
  (token s).text = "{" ∧ Steps (Item read) #[] (advance s) xs t

theorem Lifts.item {read other : ReadRule α} (f : Lifts read other lo hi) (xs) :
    Lifts (Item read xs) (Item other xs) lo hi := by
  intro s x t h
  cases h with
  | done close => exact .known .advance (.done close)
  | add ok val => exact (f val).map (.add ok)

theorem Lifts.braces {read other : ReadRule α} (f : Lifts read other (advance lo) hi) :
    Lifts (Braces read) (Braces other) lo hi := by
  rintro s x t ⟨open_,body⟩
  exact (steps f.item body).lead.map fun h => ⟨open_,h⟩

private theorem braced (p : Parse α) :
    ∃ step : Token → Array α → Parse (ForInStep (Array α)),
      (Vive.Surface.Parser.braces p = (do
        let opening ← peek
        expect "{"
        loop (step opening) #[])) ∧
      (∀ op xs s out t, Reads (step op xs) s out t ↔ Item (Reads p) xs s out t) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · unfold Vive.Surface.Parser.braces
    simp only [forIn_eq, bind_pure]
    exact rfl
  · intro op xs s out t
    simp [reads_bind, reads_ite, closes, continues, and_assoc, exists_and_left]
    constructor
    · rintro (⟨ok,_,val,rfl⟩ | ⟨close,rfl,rfl⟩)
      · exact .add ok val
      · exact .done close
    · intro h
      cases h with
      | add ok val => exact .inl ⟨ok,_,val,rfl⟩
      | done close => exact .inr ⟨close,rfl,rfl⟩

theorem braces_iff (p : Parse α) : Reads (Vive.Surface.Parser.braces p) s xs t ↔ Braces (Reads p) s xs t := by
  obtain ⟨step,eq,rule⟩ := braced p
  rw [eq]
  simp [Braces, reads_bind, loop_iff, Steps.congr (rule _), and_assoc, exists_and_left]

abbrev ArmBody (α : Type) := Token → Array Token → Token → ReadRule α

/-- The callback receives the located tag, payload names and arrow. -/
def Arm (body : ArmBody α) (s : Cursor) (x : α) (t : Cursor) : Prop :=
  Named s (token s).text ∧ ∃ names u, Payloads (advance s) names u ∧ (token u).text = "=>" ∧
    body (token s) names (token u) (advance u) x t

def Arms (body : ArmBody α) (s : Cursor) (xs : Array α) (t : Cursor) : Prop :=
  Braces (Arm body) s xs t ∧ xs ≠ #[]

theorem Lifts.arms {body other : ArmBody α}
    (f : ∀ tag names arrow, Lifts (body tag names arrow) (other tag names arrow) (advance lo) hi) :
    Lifts (Arms body) (Arms other) lo hi := by
  have arm : Lifts (Arm body) (Arm other) (advance lo) hi := by
    rintro s x t ⟨tag,names,u,vals,arrow,h⟩
    exact ((f _ _ _ h).before ((Span.advance.trans vals.span).trans .advance)).map
      fun item => ⟨tag,names,u,vals,arrow,item⟩
  rintro s xs t ⟨body,ne⟩
  exact (arm.braces body).map fun h => ⟨h,ne⟩

theorem matchArms_iff {p : Token → Array Token → Token → Parse α} {body : ArmBody α}
    (eq : ∀ tag names arrow s x t, Reads (p tag names arrow) s x t ↔ body tag names arrow s x t) :
    Reads (Vive.Surface.Parser.matchArms p) s xs t ↔ Arms body s xs t := by
  let item : Parse α := do
    let tag ← identifier
    let names ← patternPayloads
    let arrow ← peek
    expect "=>"
    p tag names arrow
  have rule : Reads item = Arm body := by
    funext s x t
    simp [item, reads_bind, payloads_iff, eq, Arm, and_assoc, exists_and_left]
  change Reads (do
    let opening ← peek
    let arms ← Vive.Surface.Parser.braces item
    if arms.isEmpty then syntaxError opening "match requires at least one arm"
    return arms) s xs t ↔ _
  simp [Arms, reads_bind, reads_ite, braces_iff, rule, and_assoc, exists_and_left]
  constructor
  · rintro ⟨_,_,h,ne,rfl,rfl⟩; exact ⟨h,ne⟩
  · rintro ⟨h,ne⟩; exact ⟨_,_,h,ne,rfl,rfl⟩

abbrev MatchArm := Token × Array Token × Token × Expr

def ValueBody (child : ExprRule) : ArmBody MatchArm := fun tag names arrow s item t =>
  ∃ e u, child 1 s e u ∧ (token u).text = ";" ∧ item = (tag,names,arrow,e) ∧ t = advance u

def MatchValue (child : ExprRule) (s : Cursor) (e : Expr) (t : Cursor) : Prop :=
  ∃ value u arms, child 1 (advance s) value u ∧ Arms (ValueBody child) u arms t ∧
    e = .matchValue (token s) value arms

theorem Lifts.matchValue {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) :
    Lifts (MatchValue child) (MatchValue other) lo hi := by
  have arm (tag names arrow) : Lifts (ValueBody child tag names arrow) (ValueBody other tag names arrow)
      (advance lo) hi := by
    rintro s x t ⟨e,u,h,semi,eq,rfl⟩
    exact ((f h).after .advance).map fun v => ⟨e,u,v,semi,eq,rfl⟩
  rintro s e t ⟨x, u, items, val, body, same⟩
  exact (f val).lead.seq (arms arm body) fun v b => ⟨x, u, items, v, b, same⟩

def valueReader : Token → Array Token → Token → Parse MatchArm := fun tag names arrow => do
  let e ← expression
  expect ";"
  return (tag,names,arrow,e)

theorem valueBody_iff (tag names arrow s item t) :
    Reads (valueReader tag names arrow) s item t ↔ ValueBody ReadExpr tag names arrow s item t := by
  simp [ValueBody, ReadExpr, valueReader, reads_bind, and_assoc, exists_and_left, eq_comm]
  simp [and_comm]

theorem matchValue_iff : Reads (primary (token s) false "match") s e t ↔ MatchValue ReadExpr s e t := by
  rw [primary]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  change Reads (do
    discard take
    let value ← expression
    let arms ← Vive.Surface.Parser.matchArms valueReader
    pure (.matchValue (token s) value arms)) s e t ↔ _
  simp [MatchValue, ReadExpr, reads_bind, reads_discard, matchArms_iff valueBody_iff,
    and_assoc, exists_and_left, eq_comm]

end ViveProofs.Parser
