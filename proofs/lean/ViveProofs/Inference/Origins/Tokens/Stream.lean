-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tokens.Tree
import ViveProofs.Parser.Modules.Graph
import ViveProofs.Parser.Terminal

/-! Each cursor in a derivation reads the same finite token stream, and valid names designate actual tokens before the end marker. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser

/-- The cursor reads this token stream. Every name admitted by the
    ordinary source reader keeps its lexical spelling and token. -/
structure Input (ts : Array Token) (s : Cursor) : Prop where
  tokens : s.tokens = ts
  mark : Terminal s.tokens
  plain : PlainNames s
  lexical : ∀ n, s.placeExpr n = .name n

theorem Input.next (h : Input ts s) (move : Span s t) : Input ts t :=
  ⟨move.tokens.trans h.tokens,move.tokens.symm ▸ h.mark,h.plain.span move,
    fun n => (congrArg (·.placeExpr n) move.same).trans (h.lexical n)⟩

theorem Input.step (h : Input ts s) : Input ts (ViveProofs.Parser.advance s) := h.next .advance

theorem Input.member {i : Nat} (h : Input ts s) : token s i ∈ ts.toList := by
  rw [←h.tokens]
  exact h.mark.member

theorem Input.named {i : Nat} (h : Input ts s) (name : Named s (token s i).text) : Present ts (token s i) :=
  ⟨h.member,h.plain _ name⟩

theorem Input.initial (mark : Terminal ts) : Input ts (Declarations.start path_ ts) :=
  ⟨rfl,mark,Declarations.start_plain,by simp [Declarations.start, Cursor.placeExpr]⟩

theorem Input.start (src : Grammar.Lexer.ParserInput path_ text picked ts) : Input ts (Declarations.start path_ ts) := by
  apply Input.initial
  rcases src with read | ⟨_,read,_⟩
  · exact lex_terminal (Grammar.Lexer.lex_ok_iff.mpr read)
  · exact mixed_terminal (Grammar.Lexer.lexMixed_ok_iff.mpr read)

abbrev Accepted (α : Type) := Array Token → α → Prop
def Emits (ok : Accepted α) (r : ReadRule α) :=
  ∀ ⦃s x t⦄, r s x t → ∀ {ts}, Input ts s → Input ts t ∧ ok ts x

abbrev Children (child : ExprRule) := ∀ m, Emits Term (child m)
abbrev Items (q : Accepted α) (ts : Array Token) (xs : Array α) := ∀ x ∈ xs, q ts x

theorem Items.push (prev : Items p ts xs) (ok : p ts x) : Items p ts (xs.push x) := by
  intro y hit
  rcases Array.mem_push.mp hit with old|rfl
  · exact prev y old
  · exact ok

theorem Items.nil : Items p ts #[] := by simp [Items]

def Add (q : Accepted α) (r : α → ReadRule (ForInStep α)) :=
  ∀ ⦃x s move t⦄, r x s move t → ∀ {ts}, Input ts s → q ts x → Input ts t ∧ q ts move.value

theorem loop_ {p : Accepted α} (w : Add p r) (steps : Steps r x s y t) (here : Input ts s) (old : p ts x) :
    Input ts t ∧ p ts y := by
  induction steps with
  | done final_ => exact w final_ here old
  | more first _ ih =>
    obtain ⟨next,valid⟩ := w first here old
    exact ih next valid

end ViveProofs.Inference.Origins.Tokens
