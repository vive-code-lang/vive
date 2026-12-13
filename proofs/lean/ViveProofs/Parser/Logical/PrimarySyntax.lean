-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.CallSyntax

/-! Logical prefixes and primaries, including conditionals, grouped
    values, quoted bytes, physical names and numeric literals. -/
namespace ViveProofs.Parser.Logical.Shapes
open Grammar (Rule Rules)
open Grammar.Rule (ref literal)
open Grammar.Angles (Supplies Grants)

theorem lit (kw : keyword s = word) (text : word ≠ "") : AngleSyntax g (literal word) s (advance s) :=
  .literal (keyword_text kw text)

theorem unary (read : Children g body child) (scope : Scope g body s)
    (kw : keyword s = word) (text : word ≠ "") (op : Grants g "prefix-op" (literal word))
    (child : child 12 (advance s) e t) : Span s t ∧ Prefix g s t := by
  obtain ⟨span,tree⟩ := read.chain 12 (by decide) scope.advance child
  exact ⟨Span.advance.trans span,.unary ((lit kw text).grant op) tree.only⟩

private theorem choose_syntax (read : Children g body child) (forms : Supplies g shapes) (scope : Scope g body s)
    (kw : keyword s = "if") (h : Choose child s e t) : Span s t ∧ Prefix g s t := by
  obtain ⟨_,_,cond,then_,_,_,yes,else_,_,no,_⟩ := h
  obtain ⟨a,test⟩ := read.full forms scope.advance cond
  have first := (Span.advance.trans a).trans .advance
  obtain ⟨b,left⟩ := read.full forms (scope.next first) yes
  have second := (first.trans b).trans .advance
  obtain ⟨c,right⟩ := read.full forms (scope.next second) no
  have pair := (AngleSyntax.literal then_).seq (left.seq ((AngleSyntax.literal else_).seq right))
  have form := (lit kw (by decide)).seq (test.seq pair)
  exact ⟨second.trans c,.start (form.grant (forms.get _ choose (by simp [shapes])))⟩

private theorem boolean (forms : Supplies g shapes)
    (kw : keyword s = word) (text : word ≠ "") (include_ : Grants g "atom" (literal word)) :
    Span s (advance s) ∧ Prefix g s (advance s) :=
  ⟨.advance,.atom forms ((lit kw text).grant include_)⟩

private theorem bracket_items (read : Children g body child) (forms : Supplies g shapes)
    (scope : Scope g body s) (h : Steps (BracketItem child) xs s ys t) :
    Span s t ∧ ∃ u, AngleSyntax g (.many element) s u ∧ AngleSyntax g (.literal "]") u t := by
  induction h with
  | done step =>
    cases step with
    | close end_ => exact ⟨.advance,_,.none,.literal end_⟩
  | more step tail ih =>
    cases step with
    | comma _ _ value comma =>
      obtain ⟨a,item⟩ := read.full forms scope value
      obtain ⟨b,_,items,close⟩ := ih (scope.next a).advance
      exact ⟨(a.trans .advance).trans b,_,(item.seq (AngleSyntax.literal comma).present).more items,close⟩
    | plain _ _ value _ =>
      obtain ⟨a,item⟩ := read.full forms scope value
      obtain ⟨b,_,items,close⟩ := ih (scope.next a)
      exact ⟨a.trans b,_,(item.seq .absent).more items,close⟩

theorem head_syntax (read : Children g body child) (forms : Supplies g shapes) (scope : Scope g body s)
    (h : Head child body (keyword s) s e t) : Span s t ∧ Prefix g s t := by
  unfold Head at h
  split at h
  · rename_i kw
    obtain ⟨bracket,_,args,_⟩ := h
    obtain ⟨span,list⟩ := arguments_syntax read forms scope.advance.advance args
    have form : AngleSyntax g contextual s t :=
      (lit kw (by decide)).seq ((AngleSyntax.literal bracket).seq list)
    exact ⟨(Span.advance.trans .advance).trans span,.start (form.grant (forms.get _ contextual (by simp [shapes])))⟩
  · rename_i kw
    obtain ⟨z,_,rfl⟩ := h
    have form : AngleSyntax g zero s _ := (lit kw (by decide)).seq (AngleSyntax.literal z)
    exact ⟨Span.advance.trans .advance,.start (form.grant (forms.get _ zero (by simp [shapes])))⟩
  · rename_i kw
    exact choose_syntax read forms scope kw h
  · contradiction
  · rename_i kw
    obtain ⟨_,items,_⟩ := h
    obtain ⟨span,_,values,close⟩ := bracket_items read forms scope.advance items
    have form : AngleSyntax g bracket s t := (lit kw (by decide)).seq (values.seq close)
    exact ⟨Span.advance.trans span,.start (form.grant (forms.get _ bracket (by simp [shapes])))⟩
  all_goals rename_i kw
  all_goals try simp only [kw,Initial] at h
  all_goals try solve
    | obtain ⟨_,v,_⟩ := h
      exact unary read scope kw (by decide) ((common forms).get _ _ (by simp [expressionShapes])) v
  · obtain ⟨name,_,b,_⟩ := h
    obtain ⟨span,id,block⟩ := scope.spawned .refl kw name b
    have valid : AngleSyntax g (Rule.token "IDENT") _ _ := .lexical id
    have form := (lit kw (by decide)).seq (valid.seq block)
    exact ⟨(Span.advance.trans .advance).trans span,
      .atom forms (form.grant ((common forms).get _ ValueShapes.spawn (by simp [expressionShapes])))⟩
  all_goals try solve
    | obtain ⟨_,rfl⟩ := h
      exact boolean forms kw (by decide) ((common forms).get _ _ (by simp [expressionShapes]))
  · obtain ⟨_,v,close,rfl⟩ := h
    obtain ⟨span,tree⟩ := read.full forms scope.advance v
    have list := tree.grant (forms.get "logical-values" value (by simp [shapes]))
    have form := (lit kw (by decide)).seq (list.seq (AngleSyntax.literal close))
    exact ⟨(Span.advance.trans span).trans .advance,.start (form.grant (forms.get _ group (by simp [shapes])))⟩
  split at h
  · rename_i quote
    obtain ⟨_,rfl⟩ := h
    have v : AngleSyntax g bytes s (advance s) := .lexical (scope.bytes .refl quote)
    exact ⟨.advance,.start (v.grant (forms.get _ bytes (by simp [shapes])))⟩
  split at h
  · rename_i mark
    obtain ⟨_,rfl⟩ := h
    have fl : AngleSyntax g (Rule.token "FLOAT") s (advance s) :=
      .lexical ((Grammar.Lexical.float_iff _).mpr (scope.decimals.at mark))
    exact ⟨.advance,.atom forms (fl.grant ((common forms).get _ _ (by simp [expressionShapes])))⟩
  split at h
  · obtain ⟨n,v,_,rfl⟩ := h
    have num : AngleSyntax g (Rule.token "INT") s (advance s) :=
      .lexical ((Grammar.Lexical.integer_iff _).mpr ⟨n,v⟩)
    exact ⟨.advance,.atom forms (num.grant ((common forms).get _ _ (by simp [expressionShapes])))⟩
  · exact callee_syntax read forms scope h

private theorem indexing (start : (token s).text = "[") (part : AngleSyntax g Shapes.selection (advance s) u)
    (stop : (token u).text = "]") : Series g suffix s (advance u) :=
  Series.single ((AngleSyntax.literal start).seq (part.seq (AngleSyntax.literal stop))).left.right.right

private theorem windowing (forms : Supplies g shapes) (start : (token s).text = "[")
    (part : AngleSyntax g Shapes.window (advance s) u) (stop : (token u).text = "]") :
    Series g suffix s (advance u) :=
  indexing start (part.grant (forms.get _ _ (by simp [shapes]))).left stop

private theorem boundedWindow (start : AngleSyntax g (Rule.optional value) a b)
    (dots : leadingDots true b) (last : AngleSyntax g value (advance b) c) :
    AngleSyntax g Shapes.window a c := by
  simp only [leadingDots,Bool.true_and,Bool.or_eq_true,beq_iff_eq] at dots
  rcases dots with open_ | closed
  · exact (start.seq ((AngleSyntax.literal open_).seq last.present)).left
  · exact (start.seq ((AngleSyntax.literal closed).seq last)).right.right

private theorem selectors (read : Children g body child) (forms : Supplies g shapes)
    (scope : Scope g body s) (h : Steps (Selector true child) x s y t) : Span s t ∧ Series g suffix s t := by
  induction h with
  | done stop => cases stop; exact ⟨.refl,Series.empty⟩
  | more step tail ih =>
    cases step with
    | mark question =>
      have op : AngleSyntax g suffix _ _ := (AngleSyntax.literal question).right.right.right
      obtain ⟨span,ops⟩ := ih scope.advance
      exact ⟨Span.advance.trans span,(Series.single op).append ops⟩
    | field dot name pick =>
      obtain ⟨before,head⟩ := selection_syntax read forms scope dot name pick
      obtain ⟨span,ops⟩ := ih (scope.next before)
      exact ⟨before.trans span,head.append ops⟩
    | bracket start part =>
      cases part with
      | whole hit =>
        simp only [whole,true_and] at hit
        have form := windowing forms start (AngleSyntax.absent.seq ((AngleSyntax.literal hit.1).seq .absent)).left hit.2
        obtain ⟨rest,ops⟩ := ih scope.advance.advance.advance
        exact ⟨((Span.advance.trans .advance).trans .advance).trans rest,form.append ops⟩
      | counted dots _ val close =>
        obtain ⟨a,count⟩ := read.full forms scope.advance.advance val
        have form := windowing forms start (boundedWindow .absent dots count) close
        have span := ((Span.advance.trans .advance).trans a).trans .advance
        obtain ⟨rest,ops⟩ := ih (scope.next span)
        exact ⟨span.trans rest,form.append ops⟩
      | tail _ lo hit =>
        simp only [whole,true_and] at hit
        obtain ⟨a,left⟩ := read.full forms scope.advance lo
        have form := windowing forms start (left.present.seq ((AngleSyntax.literal hit.1).seq .absent)).left hit.2
        have span := ((Span.advance.trans a).trans .advance).trans .advance
        obtain ⟨rest,ops⟩ := ih (scope.next span)
        exact ⟨span.trans rest,form.append ops⟩
      | interval _ lo dots _ hi close =>
        obtain ⟨a,left⟩ := read.full forms scope.advance lo
        obtain ⟨b,right⟩ := read.full forms (scope.advance.next a).advance hi
        have form := windowing forms start (boundedWindow left.present dots right) close
        have span := (((Span.advance.trans a).trans .advance).trans b).trans .advance
        obtain ⟨rest,ops⟩ := ih (scope.next span)
        exact ⟨span.trans rest,form.append ops⟩
      | window _ lo comma hi close =>
        obtain ⟨a,left⟩ := read.chain 1 (by decide) scope.advance lo
        obtain ⟨b,right⟩ := read.chain 1 (by decide) (scope.advance.next a).advance hi
        have count := (AngleSyntax.literal comma).seq (right.syntax forms)
        have index := windowing forms start ((left.syntax forms).seq count).left.right close
        have span := (((Span.advance.trans a).trans .advance).trans b).trans .advance
        obtain ⟨rest,ops⟩ := ih (scope.next span)
        exact ⟨span.trans rest,index.append ops⟩
      | address mark val close =>
        obtain ⟨a,first⟩ := read.full forms scope.advance.advance val
        have part := ((AngleSyntax.literal mark.2).present.seq first).grant (forms.get "frame-index" position (by simp [shapes]))
        have span := ((Span.advance.trans .advance).trans a).trans .advance
        obtain ⟨rest,ops⟩ := ih (scope.next span)
        exact ⟨span.trans rest,(indexing start part.right close).append ops⟩
      | index _ val close =>
        obtain ⟨a,first⟩ := read.full forms scope.advance val
        have part := (AngleSyntax.absent.seq first).grant (forms.get "frame-index" position (by simp [shapes]))
        obtain ⟨b,ops⟩ := ih (scope.advance.next a).advance
        exact ⟨((Span.advance.trans a).trans .advance).trans b,(indexing start part.right close).append ops⟩

theorem atom_syntax (read : Children g body child) (forms : Supplies g shapes) :
    Yields g body (Atom child body) (Prefix g) := by
  rintro s x t scope ⟨_,_,start,pick⟩
  obtain ⟨a,term⟩ := head_syntax read forms scope start
  obtain ⟨b,ops⟩ := selectors read forms (scope.next a) pick
  exact ⟨a.trans b,term.append ops⟩

end ViveProofs.Parser.Logical.Shapes
