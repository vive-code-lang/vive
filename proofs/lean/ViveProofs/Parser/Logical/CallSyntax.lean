-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Scope

/-! Derive a logical postfix sequence for a qualified call. A pending
    specialization always ends just before the call parenthesis. It
    can therefore occur only on the last component of the callee. -/
namespace ViveProofs.Parser.Logical.Shapes
open Grammar (Rule Rules)
open Grammar.Rule (literal optional ref many)
open Grammar.Angles (Supplies)
open Vive.Surface (Cursor)
open Applications (Applied Member Qualified)
local infixr:60 " ⋅ " => Rule.seq

private theorem fieldLiteral (forms : Supplies g shapes) (scope : Scope g body s)
    (read : FillLiteral negative s x) (sign_ : AngleSyntax g (optional (literal "-")) u s)
    (unsigned : negative = false → u = s) : AngleSyntax g (ref "field-literal") u (advance s) := by
  have number (num : AngleSyntax g magnitude s (advance s)) : AngleSyntax g (ref "field-literal") u (advance s) :=
    (sign_.seq num).grant (forms.get _ signedLiteral (by simp [shapes]))
  cases read with
  | integer _ _ n =>
    have num : AngleSyntax g (Rule.token "INT") s (advance s) :=
      .lexical ((Grammar.Lexical.integer_iff _).mpr ⟨_,n⟩)
    exact number num.left
  | decimal mark => exact number (AngleSyntax.lexical ((Grammar.Lexical.float_iff _).mpr (scope.decimals.at mark))).right
  | boolean pos word =>
    cases unsigned pos
    rcases word with h|h <;> exact (AngleSyntax.literal h).grant (forms.get _ _ (by simp [shapes]))

private theorem links (scope : Scope g body s) (h : Fields s xs t) :
    AngleSyntax g (many field) s t := by
  induction h with
  | stop => exact .none
  | cons dot name _ ih =>
    have key : AngleSyntax g core _ _ := .lexical (scope.names .advance name)
    exact ((AngleSyntax.literal dot).seq key).more (ih scope.advance.advance)

private theorem lexicalName (h : Vive.Identifier.valid (token s).text) :
    AngleSyntax g core s (advance s) :=
  .lexical ((Grammar.Lexical.core_name_iff _).mpr (.inl
    (Grammar.Lexer.name_hyphen ((Grammar.Lexical.name_iff _).mp h))))

private theorem labelLinks (h : Steps LabelField root s text t) :
    AngleSyntax g (many field) s t := by
  induction h with
  | done stop =>
    unfold LabelField at stop
    split at stop
    · simp at stop
    · rw [← stop.2]; exact .none
  | more first _ ih =>
    unfold LabelField at first
    split at first
    · next dot =>
      obtain ⟨name,rfl,_⟩ := first
      exact ((AngleSyntax.literal dot).seq (lexicalName name)).more ih
    · simp at first

/-- The positional statement stream includes a separator after each
    bare word. One marked operand can span two such grammar entries. -/
private theorem actualValue (read : Children g body child) (forms : Supplies g shapes)
    (scope : Scope g body s) (h : ActualValue true child 1 s x t) :
    Span s t ∧ ∃ u, AngleSyntax g value s u ∧ Series g nextArg u t := by
  unfold ActualValue at h
  simp only [Bool.true_and] at h
  have explicit := forms.get "frame-value-argument" labeled (by simp [shapes])
  split at h
  · rename_i mode
    simp only [Cursor.separatedMode,Vive.Surface.transferWord,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at mode
    have kw : (token s).text = "edit" ∨ (token s).text = "move" := mode.1
    have key : Vive.Identifier.valid (token s).text := by
      rcases kw with e|e <;> rw [e,Grammar.Lexical.name_iff] <;>
        simp [Grammar.Lexical.Name,Grammar.Lexical.Initial,Grammar.Lexical.Subsequent]
    have comma : (token (advance s)).text = "," := by rw [token_advance]; exact mode.2.1
    have name : AngleSyntax g head s (advance s) := (lexicalName key).grant (forms.get _ core (by simp [shapes]))
    have word := (Chain.single (m := 1) (Prefix.start name)).syntax forms
    obtain ⟨_,value,_⟩ := h
    obtain ⟨span,val⟩ := read.full forms scope.advance.advance value
    have payload : AngleSyntax g arg _ t := (AngleSyntax.absent.seq val).grant explicit
    exact ⟨(Span.advance.trans .advance).trans span,_,word,Series.single ((AngleSyntax.literal comma).seq payload)⟩
  · obtain ⟨span,val⟩ := read.full forms scope h
    exact ⟨span,_,val,Series.empty⟩

private theorem actual (read : Children g body child) (forms : Supplies g shapes)
    (scope : Scope g body s) (h : CallActual true child 1 s x t) :
    Span s t ∧ ∃ u, AngleSyntax g arg s u ∧ Series g nextArg u t := by
  unfold CallActual at h
  simp only [Bool.true_and,beq_iff_eq] at h
  have explicit := forms.get "frame-value-argument" labeled (by simp [shapes])
  split at h
  · obtain ⟨_,_,label,_,value,_⟩ := h
    have step := label.span
    obtain ⟨span,_,val,extra⟩ := actualValue read forms (scope.next step) value
    obtain ⟨_,_,key,fields,mark,_,rfl⟩ := label
    rw [scope.labels .refl] at key
    have name : AngleSyntax g core s (advance s) := lexicalName key
    have path := (name.seq (labelLinks fields)).grant (forms.get "place-path" placePath (by simp [shapes]))
    exact ⟨step.trans span,_,((path.seq (.literal mark)).present.seq val).grant explicit,extra⟩
  split at h
  · rename_i dots
    have start : AngleSyntax g (literal "..") s (advance s) := .literal dots
    refine ⟨h.span,t,?_,Series.empty⟩
    apply AngleSyntax.grant _ (forms.get "frame-value-argument" (ref "argument-range") (by simp [shapes]))
    apply AngleSyntax.grant _ (forms.get "argument-range" remaining (by simp [shapes]))
    cases h with
    | bare => exact start.seq .absent
    | source root path =>
      obtain ⟨_,_,⟨_,fields,_⟩,ending⟩ := path
      have key : AngleSyntax g core _ _ := lexicalName (Bool.and_eq_true_iff.mp root).1
      have item := (key.seq (links scope.advance.advance fields)).grant (forms.get "place-path" placePath (by simp [shapes]))
      rcases ending with ⟨dot,_,rfl⟩ | ⟨_,_,rfl⟩
      · exact start.seq (item.seq (AngleSyntax.literal dot.1).present).right.present
      · exact start.seq (item.seq .absent).right.present
    | pos arg =>
      have item := fieldLiteral forms scope.advance arg .absent (fun _ => rfl)
      exact start.seq item.left.present
    | neg minus arg =>
      have item := fieldLiteral forms scope.advance.advance arg (AngleSyntax.literal minus).present (by simp)
      exact start.seq item.left.present
  · obtain ⟨span,_,val,extra⟩ := actualValue read forms scope h
    exact ⟨span,_,(AngleSyntax.absent.seq val).grant explicit,extra⟩

private theorem parameters (read : Children g body child) (forms : Supplies g shapes)
    (scope : Scope g body s) (rest : Separated (CallActual true child 1) s ys t) :
    Span s t ∧ AngleSyntax g arguments s t := by
  have tail : Produces g body (Commas (CallActual true child 1)) (many nextArg) := by
    intro _ _ _ here h
    induction h with
    | stop => exact ⟨.refl,.none⟩
    | more comma value _ ih =>
      obtain ⟨span,_,tree,extra⟩ := actual read forms here.advance value
      obtain ⟨after,last⟩ := ih (here.advance.next span)
      exact ⟨(Span.advance.trans span).trans after,((AngleSyntax.literal comma).seq tree).more (extra _ last)⟩
  cases rest with
  | first value more =>
    obtain ⟨span,_,first,extra⟩ := actual read forms scope value
    obtain ⟨after,last⟩ := tail (scope.next span) more
    exact ⟨span.trans after,first.seq (extra _ last)⟩

theorem arguments_syntax (read : Children g body child) (forms : Supplies g shapes) :
    Produces g body (Arguments (CallActual true child)) (optional args ⋅ literal ")") := by
  intro s xs t scope h
  cases h with
  | empty close => exact ⟨.advance,AngleSyntax.absent.seq (AngleSyntax.literal close)⟩
  | nonempty _ items close =>
    obtain ⟨span,body⟩ := parameters read forms scope items
    have tree : AngleSyntax g args _ _ :=
      body.grant (forms.get _ arguments (by simp [shapes]))
    exact ⟨span.trans .advance,tree.present.seq (AngleSyntax.literal close)⟩

private def Pending (g : Rules) (s t : Cursor) :=
  s = t ∨ (AngleSyntax g spec s t ∧ (token t).text = "(")

private theorem Pending.all (h : Pending g s t) : AngleSyntax g (optional spec) s t := by
  rcases h with rfl | ⟨args,_⟩
  · exact .absent
  · exact args.present

private theorem applied (scope : Scope g body s) (h : Applied root s n t) : Pending g s t := by
  cases h with
  | same _ => exact .inl rfl
  | typed candidate _ =>
    obtain ⟨_,inside,op⟩ := candidate.call
    exact .inr ⟨scope.args .refl candidate,by simpa [token,inside] using op⟩

theorem selection_syntax (read : Children g body child) (forms : Supplies g shapes)
    (scope : Scope g body s) (dot : (token s).text = ".")
    (name : Named (advance s) (token (advance s)).text)
    (pick : Applications.Selection true child base (token (advance s)) (advance (advance s)) e t) :
    Span s t ∧ Series g suffix s t := by
  have label : AngleSyntax g core _ _ := .lexical (scope.names .advance name)
  have member : AngleSyntax g suffix _ _ := ((AngleSyntax.literal dot).seq label).left.right
  have before : Span s (advance (advance s)) := Span.advance.trans .advance
  cases pick with
  | plain _ => exact ⟨before,Series.single member⟩
  | field _ method stop =>
    rcases applied (scope.next before) method with rfl | ⟨_,open_⟩
    · exact ⟨before,Series.single member⟩
    · contradiction
  | @method n u vs _ _ method bracket vals =>
    have pending := applied (scope.next before) method
    have lead := ((before.trans method.span).trans .advance).trans (recording_span n.methodSuffix _)
    obtain ⟨after,body⟩ := arguments_syntax read forms (scope.next lead) vals
    have list : AngleSyntax g (optional args ⋅ literal ")") (advance u) t := body.focus rfl rfl rfl rfl
    have tail : AngleSyntax g suffix _ _ := (pending.all.seq ((AngleSyntax.literal bracket).seq list)).left
    exact ⟨lead.trans after,(Series.single member).append (Series.single tail)⟩

private def Callee (g : Rules) (s t : Cursor) := ∃ u, Prefix g s u ∧ Pending g u t

private theorem Callee.finish (h : Callee g s t) (end_ : (token t).text ≠ "(") : Prefix g s t := by
  obtain ⟨_,tree,args⟩ := h
  rcases args with rfl | ⟨_,open_⟩
  · exact tree
  · contradiction

private theorem fields (p : Scope g body s) (rest : Steps Member xs s ys t) (head : Callee g start s) :
    Callee g start t := by
  induction rest with
  | done stop => cases stop; exact head
  | more first _ ih =>
    cases first with
    | more dot h =>
      obtain ⟨name,args⟩ := h
      have before := head.finish (by simp [dot])
      have literal : AngleSyntax g core _ _ := .lexical (p.names .advance name)
      have field : AngleSyntax g suffix _ _ := ((AngleSyntax.literal dot).seq literal).left.right
      have inner := p.advance.advance
      exact ih (inner.next args.span) ⟨_,before.append (Series.single field),applied inner args⟩

private theorem starts (forms : Supplies g shapes) (scope : Scope g body s)
    (root : Applications.Component s first u) (rest : Steps Member #[] u xs t) : Span s t ∧ Callee g s t := by
  obtain ⟨name,args⟩ := root
  have literal : AngleSyntax g core _ _ := .lexical (scope.names .refl name)
  have begin_ : AngleSyntax g head _ _ := literal.grant (forms.get _ _ (by simp [shapes]))
  have before := Span.advance.trans args.span
  exact ⟨before.trans (Applications.members_span rest),
    fields (scope.next before) rest ⟨_,Prefix.start begin_,applied scope.advance args⟩⟩

theorem callee_syntax (read : Children g body child) (forms : Supplies g shapes) :
    Yields g body (Qualified true child) (Prefix g) := by
  intro s x t scope h
  cases h with
  | fields root rest stop =>
    obtain ⟨span,head⟩ := starts forms scope root rest
    exact ⟨span,head.finish stop⟩
  | @call n u xs v _ _ root rest bracket vals =>
    obtain ⟨span,_,head,pending⟩ := starts forms scope root rest
    have before := (span.trans .advance).trans (recording_span (Vive.Surface.callName n xs) (advance v))
    obtain ⟨after,body⟩ := arguments_syntax read forms (scope.next before) vals
    have list : AngleSyntax g (optional args ⋅ literal ")") (advance v) t := body.focus rfl rfl rfl rfl
    have actuals : AngleSyntax g suffix _ _ := (pending.all.seq ((AngleSyntax.literal bracket).seq list)).left
    exact ⟨before.trans after,head.append (Series.single actuals)⟩

end ViveProofs.Parser.Logical.Shapes
