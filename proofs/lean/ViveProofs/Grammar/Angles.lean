-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Token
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

/-- A pair of angle literals in one EBNF sequence encloses type arguments.
    References, alternatives and repetitions interpret their own sequences.
    Two comparison alternatives (as in binary-op) stay independent. The
    internal empty lexical class denotes the closing literal of a pair. -/
def annotate : Rule → Nat → Rule × Nat
  | .literal s, depth =>
    if s == "<" then (.literal s,depth+1)
    else if s == ">" && depth != 0 then (.token "",depth-1)
    else (.literal s,depth)
  | .seq a b, depth =>
    let (left,d) := annotate a depth
    let (right,n) := annotate b d
    (.seq left right,n)
  | .alt a b, depth => (.alt (annotate a 0).1 (annotate b 0).1,depth)
  | .optional a, depth => (.optional (annotate a 0).1,depth)
  | .many a, depth => (.many (annotate a 0).1,depth)
  | r, depth => (r,depth)

def mark (r : Rule) := (annotate r 0).1

def rules (g : Rules) : Rules := g.map fun (name,r) => (name,mark r)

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

/-- Prepending the marks already visited will give an expansion of the
    entire authored token stream. This invariant is erased at runtime. -/
private abbrev Prefix (raw xs : List Token) (rev : List Mark) :=
  ∀ ys, Expansion xs ys → Expansion raw (rev.reverse ++ ys)

/-- Reconstruct tokens using only the shape of the proposed marks. -/
private def replay (raw xs : List Token) (proposal rev : List Mark) (pre : Prefix raw xs rev) :
    Option { ys : List Mark // Expansion raw ys } :=
  match xs, proposal with
  | [], [] => some ⟨rev.reverse, by simpa using pre [] .nil⟩
  | t :: ts, .raw _ :: more =>
    replay raw ts more (.raw t :: rev) (by
      intro ys ok
      simpa [List.reverse_cons,List.append_assoc] using pre _ (.keep ok))
  | t :: ts, .first _ :: .second _ :: more =>
    if spelling : t.text = ">>" then
      replay raw ts more (.second t :: .first t :: rev) (by
        intro ys ok
        simpa [List.reverse_cons,List.append_assoc] using pre _ (.split spelling ok))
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
  let ⟨ys, expanded⟩ ← replay raw raw marks [] (fun _ h => h)
  if roles : check (rules g) (vocabulary v) r ys tree then
    if exactRule : check g v r (ys.map Mark.token) tree then
      return ⟨ys, expanded, check_sound roles, check_sound exactRule⟩
  none

private theorem replay_self (e : Expansion xs marks) (pre : Prefix raw xs rev) :
    replay raw xs marks rev pre = some ⟨rev.reverse ++ marks,pre _ e⟩ := by
  induction e generalizing rev with
  | nil => simp [replay]
  | keep _ ih => simp [replay,ih,List.reverse_cons,List.append_assoc]
  | split h _ ih => simp [replay,h,ih,List.reverse_cons,List.append_assoc]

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
