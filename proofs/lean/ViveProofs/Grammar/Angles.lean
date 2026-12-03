-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import ViveProofs.Grammar.Derivation

/-! A mixed-mode lexer can produce one `>>` token for two consecutive
type closers. Only those grammar positions may take half of a token.
Comparisons and shifts always consume whole tokens. -/

namespace ViveProofs.Grammar.Angles
open Vive.Surface (Token)

inductive Mark where
  | raw (t : Token)
  | first (t : Token)
  | second (t : Token)
  deriving Inhabited, Repr

def Mark.token : Mark → Token
  | .raw t => t
  | .first t => { t with text := ">" }
  | .second t => { t with text := ">", column := t.column + 1 }

/-- Exactly the productions whose literal `>` closes an angle group.
    In particular the comparison operator in `binary-op` stays literal. -/
def closes (name : String) :=
  ["frame-type-arguments", "range-type", "array-type", "object-view", "place-type", "place-parameters"].contains name

/-- Mark type closers with the empty token class. The EBNF reader accepts
    only declared lexical class names, all of which are nonempty. -/
def mark : Rule → Rule
  | .literal s => if s == ">" then .token "" else .literal s
  | .seq a b => .seq (mark a) (mark b)
  | .alt a b => .alt (mark a) (mark b)
  | .optional a => .optional (mark a)
  | .many a => .many (mark a)
  | r => r

def rules (g : Rules) : Rules :=
  g.map fun (name, r) => (name, if closes name then mark r else r)

def vocabulary (v : Vocabulary Token) : Vocabulary Mark where
  literal s x := match x with
    | .raw t => v.literal s t
    | _ => false
  token s x := if s == "" then v.literal ">" x.token else match x with
    | .raw t => v.token s t
    | _ => false

/-- Each token is retained in place, or a `>>` is used as exactly two
    adjacent closers. Their marks carry the original token and location. -/
inductive Expansion : List Token → List Mark → Prop
  | nil : Expansion [] []
  | keep (rest : Expansion xs ys) : Expansion (t :: xs) (.raw t :: ys)
  | split (spelling : t.text = ">>") (rest : Expansion xs ys) :
      Expansion (t :: xs) (.first t :: .second t :: ys)

def Mark.original : Mark → Option Token
  | .raw t | .first t => some t
  | .second _ => none

theorem Expansion.originals (e : Expansion raw marks) :
    marks.filterMap Mark.original = raw := by
  induction e <;> simp_all [Mark.original]

/-- Reconstruct tokens from the original stream. Only the shape of the
    expansion is taken from the proposer's marks. -/
private def replay (xs : List Token) (proposal : List Mark) :
    Option { ys : List Mark // Expansion xs ys } :=
  match xs, proposal with
  | [], [] => some ⟨[], .nil⟩
  | t :: ts, .raw _ :: more => do
    let ⟨tail, ok⟩ ← replay ts more
    return ⟨.raw t :: tail, .keep ok⟩
  | t :: ts, .first _ :: .second _ :: more =>
    if spelling : t.text = ">>" then do
      let ⟨tail, ok⟩ ← replay ts more
      return ⟨.first t :: .second t :: tail, .split spelling ok⟩
    else none
  | _, _ => none

/-- Both the role of each split leaf and the complete EBNF sentence
    on the resulting tokens are checked using the same tree. -/
def Derives (g : Rules) (v : Vocabulary Token) (r : Rule) (raw : List Token) : Prop :=
  ∃ marks, Expansion raw marks ∧
    Grammar.Derives (rules g) (vocabulary v) r marks ∧
    Grammar.Derives g v r (marks.map Mark.token)

def validate (g : Rules) (v : Vocabulary Token) (r : Rule) (raw : List Token)
    (tree : Tree) (marks : List Mark) : Option (PLift (Derives g v r raw)) := do
  let ⟨ys, expanded⟩ ← replay raw marks
  if roles : check (rules g) (vocabulary v) r ys tree then
    if exactRule : check g v r (ys.map Mark.token) tree then
      return ⟨ys, expanded, check_sound roles, check_sound exactRule⟩
  none

private theorem replay_self (e : Expansion xs marks) : replay xs marks = some ⟨marks,e⟩ := by
  induction e with
  | nil => rfl
  | keep _ ih => simp [replay, ih]
  | split h _ ih => simp [replay, h, ih]

theorem validates (e : Expansion xs marks)
    (marked : check (rules g) (vocabulary v) r marks tree)
    (body : check g v r (marks.map Mark.token) tree) :
    (validate g v r xs tree marks).isSome := by
  simp [validate, replay_self e, marked, body]

/-- If the original tokens contain no `>>`, validation yields a
    derivation on the exact original tokens. -/
theorem Derives.unsplit (h : Derives g v r raw) (noPair : ∀ t ∈ raw, t.text ≠ ">>") :
    Grammar.Derives g v r raw := by
  obtain ⟨ys, expanded, roles, d⟩ := h
  have equal : ys.map Mark.token = raw := by
    clear roles d
    induction expanded with
    | nil => rfl
    | keep _ ih => simp [Mark.token, ih (List.forall_mem_cons.mp noPair).2]
    | split spelling _ _ => exact ((List.forall_mem_cons.mp noPair).1 spelling).elim
  rwa [equal] at d

end ViveProofs.Grammar.Angles
