-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.PrimarySyntax

/-! Project logical expression reads onto the maintained token grammar.
    The source slice retains each physical token. Paired marks account
    for adjacent type closers inside a specialized callee. -/
namespace ViveProofs.Parser.Logical.Shapes
open Grammar (Rule Rules)
open Grammar.Rule (ref literal many optional alt)
open Grammar.Angles (Supplies)
local infixr:60 " ⋅ " => Rule.seq

private theorem set_item (forms : Supplies g shapes) (val : SetValue (token s) (advance s) x t) :
    AngleSyntax g setItem s t := by
  cases val with
  | negative sign integer =>
    have n : AngleSyntax g (Rule.token "INT") (advance s) (advance (advance s)) :=
      .lexical ((Grammar.Lexical.integer_iff _).mpr ⟨_,integer⟩)
    exact ((AngleSyntax.literal sign).seq n).grant (forms.get _ _ (by simp [shapes]))
  | number _ integer =>
    have tok : AngleSyntax g (Rule.token "INT") s (advance s) :=
      .lexical ((Grammar.Lexical.integer_iff _).mpr ⟨_,integer⟩)
    have number := tok.grant (forms.get "code-number" _ (by simp [shapes]))
    exact number.grant (forms.get _ _ (by simp [shapes]))
  | name _ valid _ =>
    have tok : AngleSyntax g (Rule.token "IDENT") s (advance s) := .lexical valid
    exact tok.grant (forms.get "logical-set-member" _ (by simp [shapes]))

private theorem members (forms : Supplies g shapes) (all : Steps Element xs s ys t) :
    ∃ u v, AngleSyntax g setItem s u ∧ AngleSyntax g (many nextItem) u v ∧ AngleSyntax g (literal "]") v t := by
  induction all with
  | done stop =>
    cases stop with
    | last val close => exact ⟨_,_,set_item forms val,.none,.literal close⟩
  | more one _ ih =>
    cases one with
    | more val comma =>
      obtain ⟨_,_,first,rest,close⟩ := ih
      exact ⟨_,_,set_item forms val,((AngleSyntax.literal comma).seq first).more rest,close⟩

private theorem elements (forms : Supplies g shapes) (h : Elements lhs s xs t) :
    AngleSyntax g (optional list ⋅ literal "]") s t := by
  cases h with
  | empty close => exact AngleSyntax.absent.seq (AngleSyntax.literal close)
  | items _ vals =>
    obtain ⟨_,_,first,rest,close⟩ := members forms vals
    exact (first.seq rest).present.seq close

private theorem member_syntax (read : Children g body child) (forms : Supplies g shapes) (op lhs) :
    Produces g body (Membership child op lhs) (alt (ref "logical-membership-set") interval) := by
  intro s x t scope h
  cases h with
  | bytes quote =>
    have one : AngleSyntax g bytes s (advance s) := .lexical (scope.bytes .refl quote)
    exact ⟨.advance,(one.grant (forms.get _ _ (by simp [shapes]))).left⟩
  | list bracket vals =>
    have tree := (AngleSyntax.literal bracket).seq (elements forms vals)
    exact ⟨Span.advance.trans vals.span,(tree.grant (forms.get _ set (by simp [shapes]))).left⟩
  | range _ _ lo dots hi =>
    obtain ⟨a,left⟩ := read.chain 5 (by decide) scope lo
    obtain ⟨b,right⟩ := read.chain 5 (by decide) (scope.next a).advance hi
    refine ⟨(a.trans .advance).trans b, ((left.bound forms).seq (AngleSyntax.seq ?_ (right.bound forms))).right⟩
    cases dots with
    | inl h => exact (AngleSyntax.literal h).left
    | inr h => exact (AngleSyntax.literal h).right

private theorem right_syntax (read : Children g body child) (forms : Supplies g shapes)
    (scope : Scope g body s) (positive : 0 < m) (active : m ≤ level s) (h : Right child lhs s x t) :
    Span s t ∧ Rest g m s t := by
  unfold Right at h
  split at h
  · rename_i kw
    obtain ⟨a,member⟩ := member_syntax read forms _ _ scope.advance h
    have low : m < 5 := by simp [level,kw] at active; omega
    exact ⟨Span.advance.trans a,Rest.low ((AngleSyntax.literal kw).seq member).right low⟩
  · rename_i op
    obtain ⟨_,v,_⟩ := h
    obtain ⟨a,tree⟩ := read.chain (level s+1) (by omega) scope.advance v
    exact ⟨Span.advance.trans a,Rest.operator tree forms (by simp [level,op]) positive active⟩

private theorem tail_syntax (read : Children g body child) (forms : Supplies g shapes)
    (scope : Scope g body s) (positive : 0 < m) (h : Tail child m seen lhs s x t) :
    Span s t ∧ Rest g m s t := by
  induction h with
  | stop _ => exact ⟨.refl,.empty⟩
  | more pow _ next _ ih =>
    obtain ⟨a,op⟩ := right_syntax read forms scope positive pow next
    obtain ⟨b,tail⟩ := ih (scope.next a)
    exact ⟨a.trans b,op.append tail⟩

private theorem ownership_op (forms : Supplies g shapes) (kw : ownership s) :
    AngleSyntax g (ref "prefix-op") s (advance s) := by
  simp only [ownership,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at kw
  rcases kw with ⟨name,_⟩ | ⟨name | name,_⟩
  all_goals exact (AngleSyntax.literal name).grant (forms.get _ _ (by simp [shapes]))

theorem layer_syntax (read : Children g body child) (forms : Supplies g shapes)
    (positive : 0 < m) : Yields g body (Layer child body m) (Chain g m) := by
  intro s x t scope h
  unfold Layer at h
  split at h
  · rename_i kw
    obtain ⟨_,val,_⟩ := h
    obtain ⟨span,operand⟩ := read.chain 12 (by decide) scope.advance val
    exact ⟨Span.advance.trans span,Chain.single (Prefix.unary (ownership_op forms kw) operand.only)⟩
  · obtain ⟨_,u,h,rest⟩ := h
    obtain ⟨a,first⟩ := atom_syntax read forms scope h
    obtain ⟨b,tail⟩ := tail_syntax read forms (scope.next a) positive rest
    exact ⟨a.trans b,u,first,tail⟩

theorem phrase (forms : Supplies g shapes) : Children g body (Phrase true body) := by
  constructor
  intro m pos s x t scope h
  induction h with
  | node child _ form ih =>
    have kids : Children g body child := ⟨fun k p _ _ _ env d => ih k _ _ _ d p env⟩
    exact layer_syntax kids forms pos scope form

end ViveProofs.Parser.Logical.Shapes

namespace ViveProofs.Parser.Logical
open Grammar.Angles (Supplies)
open Vive.Surface

/-- Projection of a located AST includes precisely the tokens the
    production reader consumed. -/
theorem value_syntax (forms : Supplies g shapes) (input : Profile true s) (scope : Scope g Block s)
    (low : 0 < m) (high : m ≤ 12) (read : ReadExpr m s e t) :
    AngleSyntax g (.ref "logical-value") s t := by
  have tree := (valueAt_iff input low high).mp read
  exact ((Shapes.phrase forms).chain m low scope tree).2.syntax forms

/-- A mixed source with valid name, byte and argument spellings and no
    unshadowed spawn needs only the live EBNF shape certificates. -/
theorem mixed_syntax (forms : Supplies g shapes) (args : Applications.ArgumentForms g)
    (source : lexMixed path text line = .ok s.tokens) (logical : s.logicalFrame = true)
    (lexical : LexicalInput s) (spawn : NoSpawn s) (low : 0 < m) (high : m ≤ 12)
    (read : ReadExpr m s e t) : AngleSyntax g (.ref "logical-value") s t := by
  have scope : Scope g Block s := Scope.of_mixed source lexical args (spawn.form (mixed_terminal source))
  exact value_syntax forms ⟨logical,lexMixed_ranked source,lexMixed_decimals source⟩ scope low high read

end ViveProofs.Parser.Logical
