-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.Surface.Frame.Arguments.Groups

/-! Each group override or named suffix supplies operands in formal order.
    These rules use the declared fields and defaults independently of
    the compiler state. -/
namespace ViveProofs.Parser.Ranges
open Vive.Surface Vive.Surface.Frame

inductive Aligned (key : β → String) (supply : β → Option α) : List β → List (Token × α) → List α → Prop
  | done : Aligned key supply [] [] []
  | named (eq : label.text = key f) (rest : Aligned key supply fs labels ys) :
      Aligned key supply (f::fs) ((label,x)::labels) (x::ys)
  | supplied (found : supply f = some x) (rest : Aligned key supply fs labels ys) :
      Aligned key supply (f::fs) labels (x::ys)

theorem Aligned.width (h : Aligned key supply fs labels ys) : ys.length = fs.length := by induction h <;> simp_all

/-- Both readers consume the same ordered overrides. To follow their shared
    traversal it suffices to describe a successful default and exclude extra labels. -/
theorem Aligned.of_selectOverrides [Monad m] {supply : β → String → m α} {accept : m (Array α) → Prop}
    (used : accept (selectOverrides key supply extra fields labels acc))
    (end_ : ∀ label, ¬accept (extra label))
    (one : ∀ f next, accept (supply f (key f) >>= next) → ∃ x, pick f = some x ∧ accept (next x)) :
    ∃ out ys, accept (pure out) ∧ out.toList = acc.toList ++ ys ∧ Aligned key pick fields labels ys := by
  induction fields generalizing labels acc with
  | nil =>
    cases labels with
    | nil => exact ⟨_,[],used,by simp,.done⟩
    | cons h t => cases h; exact (end_ _ used).elim
  | cons f fs ih =>
    cases labels
    case' cons pair rest =>
      obtain ⟨k,value⟩ := pair
      by_cases named : k.text = key f
      · simp [selectOverrides,named] at used
        obtain ⟨out,ys,ok,eq,order⟩ := ih used
        exact ⟨out,value::ys,ok,by simpa using eq,.named named order⟩
      simp [selectOverrides,named] at used
    case' nil => simp [selectOverrides] at used
    all_goals
      obtain ⟨x,found,tail⟩ := one _ _ used
      obtain ⟨out,ys,ok,eq,order⟩ := ih tail
      exact ⟨out,x::ys,ok,by simpa using eq,.supplied found order⟩

/-- The selected members extend the existing operands in order. Each
    override is used once, and Aligned.width gives the exact arity. -/
theorem group_ordered {fields : List β} {key : β → String} {supply : β → String → Except String α}
    (used : groupMembers key supply fields labels acc = .ok out) :
    ∃ ys, out.toList = acc.toList ++ ys ∧ Aligned key (fun f => (supply f (key f)).toOption) fields labels ys := by
  obtain ⟨_,ys,eq,rest⟩ := Aligned.of_selectOverrides (accept := fun p => p = Except.ok out) (pick := fun f => (supply f (key f)).toOption)
    used (by simp) (by
      intro f next h
      obtain ⟨x,sent,tail⟩ := Vive.Core.Result.bind_ok h
      exact ⟨x,by simp only [sent,Except.toOption],tail⟩)
  cases eq
  exact ⟨ys,rest⟩

private theorem labels_read {args : List α} {named : α → Option (Token × α)}
    {err : String} {labels : List (Token × α)}
    (ran : args.mapM (fun a => do
      let some pair := named a | throw err
      pure pair) = Except.ok labels) :
    args.filterMap named = labels := by
  induction args generalizing labels with
  | nil => cases ran; rfl
  | cons a rest ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨v,first,more⟩ := Vive.Core.Result.bind_ok ran
    obtain ⟨vs,read,last⟩ := Vive.Core.Result.bind_ok more
    cases e : named a with
    | none => simp [e] at first
    | some pair =>
      simp only [e] at first
      cases first
      cases last
      simp [e,ih read]

/-- Each remaining position receives its labelled operand or a default.
    With no defaults, every remaining operand comes from a label. -/
theorem suffix_ordered {args pre post : List α} {fields : List β}
    (front : args.span (fun a => (named a).isNone) = (pre,post))
    (ran : namedSuffix kind fields key args named default? = .ok out) :
    ∃ ys, out = pre ++ ys ∧
      Aligned key default? (fields.drop pre.length) (post.filterMap named) ys := by
  simp only [namedSuffix,front] at ran
  obtain ⟨labels,read,more⟩ := Vive.Core.Result.bind_ok ran
  obtain ⟨xs,used,done⟩ := Vive.Core.Result.bind_ok more
  have labelsEq := labels_read read
  cases done
  rw [labelsEq]
  obtain ⟨_,ys,fixed,eq,order⟩ := Aligned.of_selectOverrides (accept := fun p => p = Except.ok xs)
    (pick := default?) used (by intro l; split <;> simp) (by
      intro f next h
      obtain ⟨e,given,tail⟩ := Vive.Core.Result.bind_ok h
      cases d : default? f with
      | none => simp only [d,pure_bind] at given; split at given <;> cases given
      | some value =>
        simp only [d] at given
        cases given
        exact ⟨_,rfl,tail⟩)
  cases fixed
  exact ⟨ys,by simpa using eq,order⟩

/-- The positional prefix is unchanged. Remaining operands come from
    the ordered labels or the declaration's defaults. -/
theorem declared_ordered {args pre post : List Expr} {fields : List β}
    (front : args.span (fun a => (namedArgument? a).isNone) = (pre,post))
    (ran : declaredOperands kind site defaults fields key args id (fun _ e => e) id label = .ok out) :
    ∃ ys, out = pre ++ ys ∧
      Aligned (label ∘ key) (fun f => ((Std.HashMap.ofList defaults)[key f]?).map (defaultLiteral site))
        (fields.drop pre.length) (post.filterMap namedArgument?) ys := by
  simp [declaredOperands] at ran
  exact suffix_ordered front ran

end ViveProofs.Parser.Ranges
