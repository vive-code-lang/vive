-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operations.Shapes

/-! Project action trees onto S0. Ordinary actions precede a terminal
return or call. A lexical body has exactly one of its allowed transfers. -/
namespace ViveProofs.Parser.Operations
open Grammar (Rules Supplies)
open Grammar.Rule (ref)
open Declarations (Advancing)
open Vive.Surface (Cursor)
open Vive.Surface.Operations (Action)
open Vive.Surface.Operations.Reader (terminal)

def bodyName (lexical : Bool) := if lexical then "lexical-body" else "operation-body"

def Children (g : Rules) (lexical : Bool) (child : BodyRule) :=
  ∀ {s xs t}, child s xs t → ValidBody xs.toList → PlainNames s → Syntax g (ref (bodyName lexical)) s t

private theorem Exchange.syntax (r : Exchange site s a t) (plain : PlainNames s) :
    Syntax g Shapes.exchangeArgs s t := by
  obtain ⟨op,buffer,comma,num,sep,operand,cl,policy,first,last⟩ := r
  have val := (plain.advance.span buffer.span).advance
  have bit := operand.syntax (g := g) (val.span num.span).advance
  have tail := (Syntax.literal (g := g) policy).seq ((Syntax.literal first).seq (Syntax.literal last))
  have after := (Syntax.literal sep).seq (bit.seq ((Syntax.literal cl).seq tail))
  exact (Syntax.literal op).seq ((buffer.syntax plain.advance).seq ((Syntax.literal comma).seq (num.syntax.seq after)))

def actionShape (a : Action) := if terminal a then Shapes.final_ else ref "operation-action"

private theorem named_syntax (h : NamedAction child false s a t) (valid : ValidAction a) (plain : PlainNames s)
    (rules : Supplies g operationShapes) (move : Advancing child) (bodies : Children g false child) :
    Syntax g (actionShape a) s t := by
  obtain ⟨hdr,acts,_⟩ := shape_parts rules
  cases h with
  | local_ _ path _ simple bind val semi =>
    obtain ⟨_,first,rfl⟩ := path.single plain (split_same simple)
    exact ((Syntax.ident first).seq ((Syntax.literal bind).seq (val.syntax.seq (Syntax.literal semi)))).grant
      (acts "operation-action" Shapes.local_ (by simp [Shapes.acts]))
  | call _ target _ read =>
    have here := plain.span target.span.1
    cases read with
    | shared args policy yes _ =>
      cases valid with
      | call target_ left _ =>
        have hdr_ := (callee target plain target_).seq (args.syntax hdr here)
        have body := bodies yes left (here.span args.span).advance
        exact ((hdr_.seq ((Syntax.literal policy.2).seq body)).grant
          (acts "operation-call" Shapes.shared (by simp [Shapes.acts]))).right
    | split args _ yes alt no =>
      cases valid with
      | call target_ left right =>
        have hdr_ := (callee target plain target_).seq (args.syntax hdr here)
        have before := here.span args.span
        have first := bodies yes left before
        have last := bodies no (right _ rfl) (before.span (move yes)).advance
        exact ((hdr_.seq (first.seq ((Syntax.literal alt).seq last))).grant
          (acts "operation-call" Shapes.split (by simp [Shapes.acts]))).right

theorem ActionForm.ordinary (h : ActionForm child false s a t) (valid : ValidAction a) (plain : PlainNames s)
    (rules : Supplies g operationShapes) (move : Advancing child) (bodies : Children g false child) :
    Syntax g (actionShape a) s t := by
  obtain ⟨hdr,acts,_⟩ := shape_parts rules
  cases h with
  | named _ _ _ r => exact named_syntax r valid plain rules move bodies
  | returned kw val semi =>
    cases val with
    | roles _ roles =>
      have args := roles.syntax (fun a => a.span) (fun a => a.syntax hdr) plain.advance
      exact (((Syntax.literal kw).seq (args.seq (Syntax.literal semi))).grant
        (acts "operation-return" Shapes.ret (by simp [Shapes.acts]))).left
    | exit lex | transfer lex => cases lex
  | drop start name close semi =>
    have op : (token (advance s)).text = "(" := by simpa [token_advance] using start.2.2
    have arg := name.syntax (g := g) plain.advance.advance
    exact ((Syntax.literal start.2.1).seq ((Syntax.literal op).seq
      (arg.seq ((Syntax.literal close).seq (Syntax.literal semi))))).grant
        (acts "operation-action" Shapes.drop (by simp [Shapes.acts]))
  | exchange start r =>
    have args := r.syntax (g := g) plain.advance
    cases r
    exact ((Syntax.literal start.2.1).seq args).grant
      (acts "operation-action" Shapes.exchange (by simp [Shapes.acts]))

def LexicalStep (g : Rules) (s t : Cursor) := ∃ r ∈ Shapes.lexChoices, Syntax g r s t

theorem ActionForm.lexical (h : ActionForm child true s a t) (valid : ValidAction a) (plain : PlainNames s)
    (rules : Supplies g operationShapes) (move : Advancing child) (bodies : Children g true child) :
    LexicalStep g s t := by
  obtain ⟨hdr,acts,_⟩ := shape_parts rules
  cases h with
  | drop start | exchange start => cases start.1
  | returned kw read semi =>
    cases read with
    | roles raw => cases raw
    | exit _ edge names =>
      have args := names.syntax (g := g) (fun a => a.span) (fun a => a.syntax) plain.advance.advance
      refine ⟨Shapes.edge (token (advance s)).text,?_,(Syntax.literal kw).seq ((Syntax.literal rfl).seq (args.seq (Syntax.literal semi)))⟩
      rcases edge with h | h <;> simp [Shapes.lexChoices,h]
    | transfer _ _ target args =>
      cases valid with
      | forward qualified =>
        have c := ((callee target plain.advance qualified).seq (args.syntax hdr (plain.advance.span target.span.1))).grant
          (acts "lexical-call" Shapes.call (by simp [Shapes.acts]))
        exact ⟨Shapes.transfer,by simp [Shapes.lexChoices],(Syntax.literal kw).seq (c.seq (Syntax.literal semi))⟩
  | named _ _ _ read =>
    cases read with
    | local_ _ _ raw => cases raw
    | call _ target _ call =>
      cases call with
      | shared _ policy => cases policy.1
      | split args _ yes alt no =>
        cases valid with
        | call target_ left right =>
          have start := plain.span target.span.1
          have c := ((callee target plain target_).seq (args.syntax hdr start)).grant
            (acts "lexical-call" Shapes.call (by simp [Shapes.acts]))
          have before := start.span args.span
          have first := bodies yes left before
          have last := bodies no (right _ rfl) (before.span (move yes)).advance
          exact ⟨Shapes.lexCall,by simp [Shapes.lexChoices],c.seq (first.seq ((Syntax.literal alt).seq last))⟩

end ViveProofs.Parser.Operations
