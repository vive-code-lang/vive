-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Scope

/-! Each part of a qualified name carries its own type arguments. -/
namespace ViveProofs.Parser.Logical.Shapes
open Grammar (Rule Rules)
open Grammar.Rule (literal optional ref many)
open Grammar.Angles (Supplies)
open Vive.Surface (Cursor)
open Applications (Applied Member Qualified)
local infixr:60 " ⋅ " => Rule.seq

private theorem fieldLiteral (forms : Supplies g shapes) (scope : Scope g s)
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
  | supplied _ neg _ => rw [scope.signs .refl] at neg; contradiction
  | boolean pos word =>
    cases unsigned pos
    rcases word with h|h <;> exact (AngleSyntax.literal h).grant (forms.get _ _ (by simp [shapes]))

private theorem links (scope : Scope g s) (h : Fields s xs t) :
    AngleSyntax g (many field) s t := by
  induction h with
  | stop => exact .none
  | cons dot name _ ih =>
    have key : AngleSyntax g core _ _ := .lexical (scope.names .advance name)
    exact ((AngleSyntax.literal dot).seq key).more (ih scope.advance.advance)

private theorem labelLinks (forms : Supplies g shapes) (scope : Scope g s) (h : Steps LabelField root s text t) :
    AngleSyntax g (many (literal "." ⋅ ref "name-part")) s t := by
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
      have key : AngleSyntax g core _ _ := .lexical (scope.names .advance name.named)
      have part := key.grant (forms.get "name-part" core (by simp [shapes]))
      exact ((AngleSyntax.literal dot).seq part).more (ih scope.advance.advance)
    · simp at first

private theorem actual (read : Children g child) (forms : Supplies g shapes)
    (scope : Scope g s) (h : CallActual child 1 s x t) :
    Span s t ∧ AngleSyntax g arg s t := by
  unfold CallActual at h
  simp only [Bool.true_and,beq_iff_eq] at h
  have explicit := forms.get "frame-value-argument" labeled (by simp [shapes])
  split at h
  · obtain ⟨_,_,label,_,value,_⟩ := h
    have step := label.span
    obtain ⟨span,val⟩ := read.full forms (scope.next step) value
    obtain ⟨_,_,key,fields,mark,_,rfl⟩ := label
    rw [scope.labels .refl] at key
    have name : AngleSyntax g core s (advance s) := .lexical (scope.names .refl key.named)
    have part := name.grant (forms.get "name-part" core (by simp [shapes]))
    have path := (part.seq (labelLinks forms scope.advance fields)).grant (forms.get "argument-label" labelPath (by simp [shapes]))
    exact ⟨step.trans span,((path.seq (.literal mark)).present.seq val).grant explicit⟩
  split at h
  · rename_i dots
    obtain ⟨_,h⟩ := h
    have start : AngleSyntax g (literal "..") s (advance s) := .literal dots
    refine ⟨h.span,?_⟩
    apply AngleSyntax.grant _ (forms.get "frame-value-argument" (ref "argument-range") (by simp [shapes]))
    apply AngleSyntax.grant _ (forms.get "argument-range" remaining (by simp [shapes]))
    cases h with
    | bare => exact start.seq .absent
    | source root path =>
      obtain ⟨_,⟨_,fields,_⟩,_⟩ := path
      have named : Named (advance s) (token (advance s)).text := by
        have allowed := (Bool.and_eq_true_iff.mp root).1
        simp only [Vive.Surface.Frame.placeWord,Vive.Surface.Frame.placeName,Vive.Surface.Frame.quotedName,
          Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at allowed
        rcases allowed with (id | hidden) | quote
        · exact .inl id
        · exact .inr (.inr (.inr hidden))
        · exact .inr (.inl quote)
      have key : AngleSyntax g core _ _ := .lexical (scope.names .advance named)
      have item := (key.seq (links scope.advance.advance fields)).grant (forms.get "place-path" placePath (by simp [shapes]))
      exact start.seq item.right.present
    | pos arg =>
      have item := fieldLiteral forms scope.advance arg .absent (fun _ => rfl)
      exact start.seq item.left.present
    | neg minus arg =>
      have item := fieldLiteral forms scope.advance.advance arg (AngleSyntax.literal minus).present (by simp)
      exact start.seq item.left.present
  · obtain ⟨span,val⟩ := read.full forms scope h
    exact ⟨span,(AngleSyntax.absent.seq val).grant explicit⟩

private theorem parameters (read : Children g child) (forms : Supplies g shapes)
    (scope : Scope g s) (rest : Separated (CallActual child 1) s ys t) :
    Span s t ∧ AngleSyntax g arguments s t := by
  have tail : Produces g (Commas (CallActual child 1)) (many nextArg) := by
    intro _ _ _ here h
    induction h with
    | stop => exact ⟨.refl,.none⟩
    | more comma value _ ih =>
      obtain ⟨span,tree⟩ := actual read forms here.advance value
      obtain ⟨after,last⟩ := ih (here.advance.next span)
      exact ⟨(Span.advance.trans span).trans after,((AngleSyntax.literal comma).seq tree).more last⟩
  cases rest with
  | first value more =>
    obtain ⟨span,first⟩ := actual read forms scope value
    obtain ⟨after,last⟩ := tail (scope.next span) more
    exact ⟨span.trans after,first.seq last⟩

theorem arguments_syntax (read : Children g child) (forms : Supplies g shapes) :
    Produces g (Arguments (CallActual child)) (optional args ⋅ literal ")") := by
  intro s xs t scope h
  cases h with
  | empty close => exact ⟨.advance,AngleSyntax.absent.seq (AngleSyntax.literal close)⟩
  | nonempty _ items close =>
    obtain ⟨span,body⟩ := parameters read forms scope items
    have tree : AngleSyntax g args _ _ :=
      body.grant (forms.get _ arguments (by simp [shapes]))
    exact ⟨span.trans .advance,tree.present.seq (AngleSyntax.literal close)⟩

private theorem applied (scope : Scope g s) (h : Applied root s n t) :
    AngleSyntax g (optional spec) s t := by
  cases h with
  | same _ => exact .absent
  | typed candidate _ => exact (scope.args .refl candidate).present

private theorem selected (dot : (token s).text = ".") (name : AngleSyntax g core (advance s) u)
    (types : AngleSyntax g (optional spec) u t) : AngleSyntax g suffix s t :=
  ((AngleSyntax.literal dot).seq (name.seq types)).left.right

theorem selection_syntax (read : Children g child) (forms : Supplies g shapes)
    (scope : Scope g s) (dot : (token s).text = ".")
    (name : Named (advance s) (token (advance s)).text)
    (pick : Applications.Selection child base (token (advance s)) (advance (advance s)) e t) :
    Span s t ∧ Series g suffix s t := by
  have label : AngleSyntax g core _ _ := .lexical (scope.names .advance name)
  have before : Span s (advance (advance s)) := Span.advance.trans .advance
  cases pick with
  | plain _ => exact ⟨before,Series.single (selected dot label .absent)⟩
  | field _ method _ =>
    exact ⟨before.trans method.span,Series.single (selected dot label (applied (scope.next before) method))⟩
  | @method n u vs _ _ method bracket vals =>
    have member := selected dot label (applied (scope.next before) method)
    have lead := (before.trans method.span).trans .advance
    obtain ⟨after,body⟩ := arguments_syntax read forms (scope.next lead) vals
    have tail : AngleSyntax g suffix _ _ := ((AngleSyntax.literal bracket.1).seq body).left
    exact ⟨lead.trans after,(Series.single member).append (Series.single tail)⟩

private theorem fields (p : Scope g s) (rest : Steps Member xs s ys t) (head : Prefix g start s) :
    Prefix g start t := by
  induction rest with
  | done stop => cases stop; exact head
  | more first _ ih =>
    cases first with
    | more dot h =>
      obtain ⟨name,args⟩ := h
      have inner := p.advance.advance
      have field := selected dot (.lexical (p.names .advance name)) (applied inner args)
      exact ih (inner.next args.span) (head.append (Series.single field))

private theorem starts (forms : Supplies g shapes) (scope : Scope g s)
    (root : Applications.Component s first u) (rest : Steps Member #[] u xs t) : Span s t ∧ Prefix g s t := by
  obtain ⟨name,args⟩ := root
  have literal : AngleSyntax g core _ _ := .lexical (scope.names .refl name)
  have name_ : AngleSyntax g typedName _ _ := literal.seq (applied scope.advance args)
  have begin_ : AngleSyntax g head _ _ := name_.grant (forms.get _ _ (by simp [shapes]))
  have before := Span.advance.trans args.span
  exact ⟨before.trans (Applications.members_span rest),fields (scope.next before) rest (Prefix.start begin_)⟩

theorem callee_syntax (read : Children g child) (forms : Supplies g shapes) :
    Yields g (Qualified child) (Prefix g) := by
  intro s x t scope h
  cases h with
  | fields root rest _ => exact starts forms scope root rest
  | call root rest bracket vals =>
    obtain ⟨span,head⟩ := starts forms scope root rest
    have before := span.trans .advance
    obtain ⟨after,body⟩ := arguments_syntax read forms (scope.next before) vals
    have actuals : AngleSyntax g suffix _ _ := ((AngleSyntax.literal bracket.1).seq body).left
    exact ⟨before.trans after,head.append (Series.single actuals)⟩

end ViveProofs.Parser.Logical.Shapes
