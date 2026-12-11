-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tokens.Stream
import ViveProofs.Parser.Qualified

/-! References and their selector operands retain the variable tokens of the original cursor. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser

private theorem actuals (f : Children child) : Emits (Items Term) (Arguments child) := by
  intro _ _ _ args _ ctx
  cases args with
  | empty => exact ⟨ctx.step,Items.nil⟩
  | nonempty _ values _ =>
    obtain ⟨next,ok⟩ := (f 1).separated values ctx
    exact ⟨next.step,fun _ h => ok _ (Array.mem_toList.mpr h)⟩

private theorem fields (x : Term ts base) (xs : List Token) : Term ts (xs.foldl Expr.field base) := by
  induction xs generalizing base with
  | nil => exact x
  | cons _ _ ih => exact ih (.field x)

theorem reference (f : Children child) : Emits Term (Reference child) := by
  intro _ _ _ h _ ctx
  cases h with
  | fields root links _ =>
    rw [ctx.lexical]
    exact ⟨ctx.step.next links.span,fields (.name (ctx.named root)) _⟩
  | call _ links _ args =>
    obtain ⟨end_,ok⟩ := actuals f args ((ctx.step.next links.span).step.next (recording_span ..))
    exact ⟨end_,.call ok⟩

private theorem fill (value : FillLiteral neg s e) (ctx : Input ts s) : Term ts e := by
  cases value with
  | integer => exact .literal
  | decimal => exact .reference ctx.member
  | boolean => exact .boolean

private theorem components {root text : String} (h : Steps LabelField root s text t) (ctx : Input ts s) :
    ∃ xs, LabelComponents ts xs ∧ spelling root xs = text := by
  induction h with
  | done stop =>
    unfold LabelField at stop
    split at stop
    · simp at stop
    · exact ⟨[],by simp [LabelComponents],ForInStep.done.inj stop.1⟩
  | more first _ ih =>
    unfold LabelField at first
    split at first
    · obtain ⟨name,rfl,eq⟩ := first
      cases ForInStep.yield.inj eq
      obtain ⟨xs,held,same⟩ := ih ctx.step.step
      exact ⟨_,List.forall_mem_cons.mpr ⟨⟨ctx.step.member,name⟩,held⟩,same⟩
    · simp at first

private theorem actualValue (f : Children child) : Children (ActualValue logical child) := by
  intro m s e t arg ts ctx
  unfold ActualValue at arg
  split at arg
  · obtain ⟨value,inner,rfl⟩ := arg
    obtain ⟨next,held⟩ := f m inner ctx.step.step
    exact ⟨next,.unary held⟩
  exact f m arg ctx

private theorem actual (f : Children child) : Children (CallActual logical child) := by
  intro m s e t arg ts ctx
  unfold CallActual at arg
  split at arg
  · obtain ⟨key,_,label,_,value,rfl⟩ := arg
    obtain ⟨next,ok⟩ := actualValue f m value (ctx.next label.span)
    obtain ⟨_,_,_,names,_,rfl,_⟩ := label
    obtain ⟨xs,held,rfl⟩ := components names ctx.step
    refine ⟨next,.binary ?_ ok⟩
    cases xs with
    | nil => exact .reference ctx.member
    | cons x xs => exact .qualified ctx.member held (qualified_not_name _ x xs)
  split at arg
  · refine ⟨ctx.next arg.span,?_⟩
    cases arg with
    | bare => exact .reference ctx.member
    | source _ path =>
      obtain ⟨_,_,⟨xs,links,rfl⟩,ending⟩ := path
      have source := fields (.reference (ctx.step.member (i := 0))) xs
      rcases ending with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> rw [ctx.step.lexical]
      · exact .binary source (.reference (ctx.step.step.next links.span).member)
      · exact .field source
    | pos value => exact .unary (fill value ctx.step)
    | neg _ value => exact .unary (.unary (fill value ctx.step.step))
  exact actualValue f m arg ctx

private theorem selector (f : Children child) : Add Term (Selector logical child) := by
  intro _ _ _ _ h _ ctx base
  cases h with
  | stop => exact ⟨ctx,base⟩
  | mark => exact ⟨ctx.step,.propagate base⟩
  | field _ _ pick =>
    cases pick with
    | plain => exact ⟨ctx.step.step,.field base⟩
    | field _ name _ => exact ⟨ctx.step.step.next name.span,.field base⟩
    | method _ name _ args =>
      obtain ⟨next,ok⟩ := actuals (actual f) args ((ctx.step.step.next name.span).step.next (recording_span ..))
      refine ⟨next,.call ?_⟩
      intro x member
      rcases Array.mem_append.mp member with first | rest
      · simpa only [Array.mem_singleton.mp first] using base
      · exact ok x rest
  | whole => exact ⟨ctx.step.step.step,.window base .literal (.reference ctx.step.member)⟩
  | counted _ _ _ count _ =>
    obtain ⟨next,ok⟩ := f 1 count ctx.step.step
    exact ⟨next.step,.window base .literal ok⟩
  | tail _ _ lo _ =>
    obtain ⟨next,left⟩ := f 1 lo ctx.step
    exact ⟨next.step.step,.window base left (.unary (.reference next.member))⟩
  | interval _ _ lo _ _ hi _ =>
    obtain ⟨next,left⟩ := f 1 lo ctx.step
    obtain ⟨end_,right⟩ := f 1 hi next.step
    exact ⟨end_.step,.window base left (.unary right)⟩
  | address _ _ val _ =>
    obtain ⟨next,ok⟩ := f 1 val ctx.step.step
    exact ⟨next.step,.index base (.unary ok)⟩
  | index _ _ val _ =>
    obtain ⟨next,ok⟩ := f 1 val ctx.step
    exact ⟨next.step,.index base ok⟩
  | window _ _ lo _ hi _ =>
    obtain ⟨next,left⟩ := f 1 lo ctx.step
    obtain ⟨end_,right⟩ := f 1 hi next.step
    exact ⟨end_.step,.window base left right⟩

theorem suffix (f : Children child) (v : Suffix logical child base s e t) (ctx : Input ts s) (src : Term ts base) :
    Input ts t ∧ Term ts e := by
  exact loop_ (selector f) v ctx src

end ViveProofs.Inference.Origins.Tokens
