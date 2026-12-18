-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Places
import Vive.Surface.Frame.Arguments
import Vive.Surface.Frame.OperandHints
import ViveProofs.CoreSyntax.Layouts.Order
import ViveProofs.Parser.Arguments.Binding
import ViveProofs.Parser.Pass

/-! Range expansion builds an ordered list of operands. It preserves
    the written expressions for overrides, including effectful ones. -/
namespace ViveProofs.Parser.Ranges
open Vive.Surface Vive.Surface.Frame
open Vive.Compiler.Correspondence.Framed (expandRangeM_iff)

private theorem refused : ¬Reads (Frame.problem mark msg : Compile α) s x t := by
  intro h; cases h

def positional (args : List Expr) := args.filter fun e => (namedArgument? e).isNone

private abbrev Parts (α : Type) := MProd Bool (MProd (Array (Token × α)) (Array α))

private theorem partitioned {named : α → Option (Token × α)}
    {step : α → Parts α → Compile (ForInStep (Parts α))} {args : List α}
    (read : Reads (forIn args a step) s z t)
    (one : ∀ x a u r v, Reads (step x a) u r v →
      ∃ b, r = .yield b ∧ v = u ∧ b.2.1.toList = a.2.1.toList ++ (named x).toList ∧
        b.2.2.toList = a.2.2.toList ++ [x].filter (fun x => (named x).isNone)) :
    t = s ∧ z.2.1.toList = a.2.1.toList ++ args.filterMap named ∧
    z.2.2.toList = a.2.2.toList ++ args.filter (fun x => (named x).isNone) := by
  induction args generalizing s a with
  | nil => cases read; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at read
    obtain ⟨_,_,first,rest⟩ := (reads_bind ..).mp read
    obtain ⟨_,rfl,rfl,h,k⟩ := one _ _ _ _ _ first
    obtain ⟨rfl,left,right⟩ := ih rest
    rw [left,right,h,k]
    cases e : named x <;> simp [e,List.append_assoc]

private theorem middle {named : α → Option (Token × α)}
    (seg : (args.filter (fun x => (named x).isNone)).span (!isRange ·) = (pre,gap::post))
    (ok : Reads (namedRange site args fields isRange named fill) s out t) :
    pre.length + post.length ≤ fields.length ∧ ∃ ys,
      Reads (fill gap ((fields.drop pre.length).take (fields.length - pre.length - post.length))
        (args.filterMap named)) s ys t ∧ out = pre ++ ys ++ post := by
  unfold namedRange at ok
  obtain ⟨⟨_,labels,slots⟩,_,scan,done⟩ := (reads_bind ..).mp ok
  obtain ⟨rfl,names,values⟩ := partitioned (named := named) scan (by
    intro x a u r v h
    dsimp only at h
    cases e : named x <;> simp [e,reads_ite,refused] at h
    · exact ⟨_,h.1.symm,h.2.symm,by simp [e]⟩
    · exact ⟨_,h.2.1.symm,h.2.2.symm,by simp [e]⟩)
  change slots.toList = args.filter (fun x => (named x).isNone) at values
  change labels.toList = args.filterMap named at names
  dsimp only at done
  rw [values,names] at done
  exact ((expandRangeM_iff site _ fields _ _ seg).mp done).2

def supplied (s : State) (target : Option Vive.Source.LogicalCall) (gap : Expr) (key : String)
    (mode : Expr → String) (byValue := true) : Option Expr := do
  let label := rangeLabel gap (inputLabel (inputLabels target) key)
  let source := (s.operandSources gap s.inputViews.fields target).get key
  let value ← suppliedOperand s label source
  let requested := mode value
  let mode := operandMode source requested
  let value := filledValue value byValue requested
  return if mode.isEmpty then value else .unary (gap.site.token mode) value

private theorem aligned {pick : State → β → Option α}
    (used : Reads (placeOverrides omitted labels key supply) s out t)
    (one : ∀ f u x v, Reads (supply f (key f)) u x v → v = u ∧ pick u f = some x) :
    t = s ∧ Aligned key (pick s) omitted labels out := by
  unfold placeOverrides at used
  obtain ⟨xs,_,walk,tail⟩ := (reads_bind ..).mp used
  obtain ⟨rfl,rfl⟩ := (reads_pure _).mp tail
  obtain ⟨_,ys,fixed,eq,order⟩ := Aligned.of_selectOverrides (accept := fun p => Reads p s xs _) (pick := pick s)
    walk (by simp [reads_ite,refused]) (by
      intro f next h
      obtain ⟨x,_,sent,rest⟩ := (reads_bind ..).mp h
      obtain ⟨rfl,chosen⟩ := one _ _ _ _ sent
      exact ⟨x,chosen,rest⟩)
  obtain ⟨rfl,rfl⟩ := (reads_pure _).mp fixed
  exact ⟨rfl,eq.symm ▸ order⟩

def scope (s : State) : Vive.Source.InputGroups := s.logical.inputGroups

/-- Resolve qualified input groups before filling any remaining run. -/
def grouped (s : State) (target : Option Vive.Source.LogicalCall) (args : List Expr) (fields : List β)
    (key : β → String) (mode : β → Expr → String) : Except String (List Expr) :=
  groupArguments (scope s) target args fields id (fun _ e => e)
    (fun e m => if m.isEmpty then e else .unary (e.site.token m) e) key mode (available := s.calls.placeVisible)

private theorem resolve {go : List Expr → Compile (List Expr)}
    (ok : Reads (if (scope s).widths.isEmpty then pure given >>= go else
      match grouped s target given fields key mode with
      | .error reason => problem site reason >>= go
      | .ok xs => pure xs >>= go) s out t) :
    ∃ args, grouped s target given fields key mode = .ok args ∧ Reads (go args) s out t := by
  split at ok
  · next empty => exact ⟨given,by simp [grouped,groupArguments,empty]; rfl,ok⟩
  · split at ok
    · simp [refused] at ok
    · exact ⟨_,by assumption,ok⟩

private theorem returned {a : α} (h : Reads (pure a) u x v) : v = u ∧ some a = some x := by
  obtain ⟨rfl,rfl⟩ := (reads_pure a).mp h
  exact ⟨rfl,rfl⟩

/-- After input groups expand, each override of the remaining range keeps its
    expression and declaration order. Filling the range leaves the state unchanged. -/
theorem ordered_after_groups (site : Token) (given : List Expr) (fields : List β)
    (key : β → String) (mode : β → Expr → String)
    (ok : Reads (expandArguments site given fields key mode byValue target) s out t) :
    ∃ args, grouped s target given fields key mode = .ok args ∧
    ∀ {pre gap post}, (positional args).span (!rangeArgument ·) = (pre,gap::post) →
    t = s ∧ out.length = fields.length ∧ ∃ ys, out = pre ++ ys ++ post ∧
      Aligned (inputLabel (inputLabels target) ∘ key) (fun f => supplied s target gap (key f) (mode f) (byValue f))
        ((fields.drop pre.length).take (fields.length - pre.length - post.length))
        (args.filterMap namedArgument?) ys := by
  unfold expandArguments at ok
  obtain ⟨_,_,get_,ok⟩ := (reads_bind ..).mp ok
  obtain ⟨rfl,rfl⟩ := reads_get.mp get_
  obtain ⟨args,exp,ok⟩ := resolve ok
  refine ⟨args,exp,?_⟩
  intro pre gap post seg
  obtain ⟨bound,ys,fill,eq⟩ := middle seg ok
  let selected := fun (_ : State) f => supplied s target gap (key f) (mode f) (byValue f)
  obtain ⟨rfl,order⟩ := aligned (pick := selected) fill (by
    intro f u x v h
    unfold selected supplied
    dsimp only [expandArguments.supply,Function.comp_apply] at h ⊢
    generalize suppliedOperand s (rangeLabel gap (inputLabel (inputLabels target) (key f)))
      ((s.operandSources gap s.inputViews.fields target).get (key f)) = choice at h ⊢
    cases choice with
    | none => exact (refused h).elim
    | some _ => exact returned h)
  refine ⟨rfl,?_,_,eq,order⟩
  rw [eq,List.length_append,List.length_append,order.width]
  simp only [List.length_take,List.length_drop]
  omega

/-- With no qualified input groups, the positional span is that of the written call. -/
theorem ordered (site : Token) (args : List Expr) (fields : List β) (key : β → String) (mode : β → Expr → String)
    {s : State} (empty : (scope s).widths.isEmpty)
    (seg : (positional args).span (!rangeArgument ·) = (pre,gap::post))
    (ok : Reads (expandArguments site args fields key mode byValue target) s out t) :
    t = s ∧ out.length = fields.length ∧ ∃ ys, out = pre ++ ys ++ post ∧
      Aligned (inputLabel (inputLabels target) ∘ key) (fun f => supplied s target gap (key f) (mode f) (byValue f))
        ((fields.drop pre.length).take (fields.length - pre.length - post.length))
        (args.filterMap namedArgument?) ys := by
  obtain ⟨_,resolved,order⟩ := ordered_after_groups site args fields key mode ok
  simp [grouped,groupArguments,empty] at resolved
  cases resolved
  exact order seg

def framePlace (site : Token) (gap : FrameActual) (c : Callable) (views : Callables.InputViews)
    (s : State) (f : Vive.Source.Field) : Option FrameActual :=
  let name := inputLabel (inputLabels c.frame.logical) (frameKey f)
  match frameSource s (rangeLabel (gap.operand site.toSite) name) c views
      ((s.operandSources (gap.operand site.toSite) views.fields c.frame.logical).get (frameKey f)) f with
  | some input => some input
  | none =>
    match s.role? (rangeLabel (gap.operand site.toSite) name) with
    | none => none
    | some t => if name == anonymousResult || (requiredPlace f && !s.cursor.hasPlace t.text) then none else some (.atName t)

/-- Overrides keep their modes and selectors. Unspecified positions
    use the range's source and preserve declaration order. -/
theorem frame_ordered (site : Token) (args : List FrameActual) (c : Callable)
    (seg : (args.filter (·.named?.isNone)).span (!FrameActual.range ·) = (pre,gap::post))
    (ok : Reads (forwardFrame site args c views) s out t) :
    t = s ∧ out.length = c.frame.entry.length ∧ ∃ ys, out = pre ++ ys ++ post ∧
      Aligned (inputLabel (inputLabels c.frame.logical) ∘ frameKey) (framePlace site gap c views s)
        ((c.frame.entry.drop pre.length).take (c.frame.entry.length - pre.length - post.length))
        (args.filterMap FrameActual.named?) ys := by
  obtain ⟨bound,ys,fill,eq⟩ := middle seg ok
  simp only [pure_bind] at fill
  split at fill <;> try exact (refused fill).elim
  obtain ⟨_,_,get_,fill⟩ := (reads_bind ..).mp fill
  obtain ⟨rfl,rfl⟩ := reads_get.mp get_
  obtain ⟨rfl,order⟩ := aligned (pick := fun _ => framePlace site gap c views s) fill (by
    intro f u x v h
    unfold framePlace
    dsimp only [Function.comp_apply] at h ⊢
    simp only [rangeLabel] at h ⊢
    generalize frameSource s {rangeToken (gap.operand site.toSite) with
      text := inputLabel (inputLabels c.frame.logical) (frameKey f)} c views
      ((s.operandSources (gap.operand site.toSite) views.fields c.frame.logical).get (frameKey f)) f = value at h ⊢
    cases value with
    | some n => exact returned h
    | none =>
      simp only at h
      split at h <;> try exact (refused h).elim
      simp only [State.forwardRole,reads_ite,refused,rangeLabel] at h ⊢
      generalize s.role? {rangeToken (gap.operand site.toSite) with
        text := inputLabel (inputLabels c.frame.logical) (frameKey f)} = role at h ⊢
      cases role with
      | none => simp [refused] at h
      | some t =>
        simp [reads_ite,refused,reads_pure] at h
        obtain ⟨named,live,rfl,rfl⟩ := h
        simpa [named] using live)
  refine ⟨rfl,?_,ys,eq,order⟩
  rw [eq,List.length_append,List.length_append,order.width]
  simp only [List.length_take,List.length_drop]
  omega

open Vive.Source (Field Formal) in
inductive SlotAlignment : List Field → List α → List Formal × List α → Prop where
  | nil : SlotAlignment [] [] ([],[])
  | slot (tail : SlotAlignment fs xs (fields,places)) :
      SlotAlignment (.slot f :: fs) (x :: xs) (f :: fields,x :: places)
  | group (tail : SlotAlignment fs xs row) : SlotAlignment (.group g :: fs) (x :: xs) row
  | capability (tail : SlotAlignment fs xs row) : SlotAlignment (.capability cap :: fs) (x :: xs) row

/-- A store supplies the leading roles and lends grants separately.
    Each remaining individual slot keeps its operand beside any groups. -/
theorem grouped_ordered (c : CallLayout) (skip : Nat) (args : List α)
    (grouped : c.slots? = none) (width : (c.callee.argumentFields skip).length = args.length) :
    SlotAlignment (c.callee.argumentFields skip) args (c.individuals skip args) := by
  simp only [CallLayout.individuals,grouped,width,bne_self_eq_false,Bool.false_eq_true,if_false]
  generalize c.callee.argumentFields skip = fs at *
  induction fs generalizing args with
  | nil => cases args <;> cases width; exact .nil
  | cons f fs ih =>
    cases args with
    | nil => cases width
    | cons x xs =>
      have tail := ih xs (Nat.succ.inj width)
      cases f with
      | slot _ => exact .slot tail
      | group _ => exact .group tail
      | capability _ => exact .capability tail

section Widening
open CoreSyntax.Layouts (Matches)

variable (c : Callable) (shapes : RecordShapes) (typeOf : String → Compile (Option String))
    (promote : String → String → Vive.Core.IntDomain → Compile String)

def InputValue (hints : Std.HashMap String String) (row : Vive.Source.Field × String) (value : String) :=
  value = row.2 ∨ ∃ f ty src domain s t u,
    row.1 = .slot f ∧ (c.mode f = .read ∨ c.mode f = .value) ∧ (c.inputHint f <|> hints[f.name]?) = some ty ∧
    Reads (typeOf row.2) s src t ∧ shapes.integerFit src (some ty) = .wider domain ∧
    Reads (promote row.2 ty domain) t value u

private theorem inputValue (read : Reads (c.widenInput shapes hints f x typeOf promote) s y t) :
    InputValue c shapes typeOf promote hints (.slot f,x) y := by
  unfold Callable.widenInput at read
  by_cases ok : (c.mode f == .read || c.mode f == .value) = true
  · simp only [ok,if_true,pure_bind] at read
    split at read
    · rename_i ty hint
      obtain ⟨src,mid,prior,after_⟩ := (reads_bind _ _).mp read
      split at after_
      · rename_i d fit
        right
        refine ⟨f,ty,src,d,s,mid,t,rfl,?_,hint,prior,fit,after_⟩
        generalize c.mode f = mode at ok ⊢
        cases mode <;> first | exact .inl rfl | exact .inr rfl | contradiction
      · left; exact ((reads_pure _).mp after_).1.symm
    · left; exact ((reads_pure _).mp read).1.symm
  · simp only [if_neg ok] at read
    left; exact ((reads_pure _).mp read).1.symm

/-- Each supplied place stays at its declared position. Changing
    an operand requires a readable integer and a wider target. -/
theorem widened_ordered (width : entry.length = xs.length)
    (read : Reads (c.widenInputs calls shapes entry xs typeOf promote) s ys t) :
    ∃ hints mid, Reads (calls.slotHints c shapes (entry.zip xs) typeOf) s hints mid ∧
      Matches (InputValue c shapes typeOf promote hints) (entry.zip xs) ys := by
  simp only [Callable.widenInputs,width,beq_self_eq_true,if_true,pure_bind] at read
  replace read := (reads_bind _ _).mp read
  obtain ⟨hints,mid,selected,read⟩ := read
  refine ⟨hints,mid,selected,?_⟩
  clear selected
  generalize entry.zip xs = rows at *
  induction rows generalizing mid ys with
  | nil => cases read; exact .nil
  | cons row rows ih =>
    rw [List.mapM_cons] at read
    obtain ⟨y,u,first,after_⟩ := (reads_bind _ _).mp read
    obtain ⟨rest,_,more,finish⟩ := (reads_bind _ _).mp after_
    cases finish
    refine .cons ?_ (ih _ more)
    obtain ⟨f,x⟩ := row
    cases f with
    | slot f => exact inputValue c shapes typeOf promote first
    | group _ | capability _ => left; exact ((reads_pure _).mp first).1.symm

end Widening

private theorem SlotAlignment.restore (ordered : SlotAlignment fields xs row) (extra : List String) :
    restoreMarkers (fields.zipWith (fun field n => if field matches .slot _ then none else some n) xs)
      (row.2 ++ extra) = xs ++ extra := by
  induction ordered with
  | nil => rfl
  | @slot _ _ _ _ _ x _ ih | @group _ _ _ _ x _ ih | @capability _ _ _ _ x _ ih =>
    exact congrArg (x :: ·) ih

/-- Replacements of individual worker slots keep every group in place.
    A closure's hidden arguments follow the declared frame. -/
theorem worker_ordered (c : CallLayout) (written row extra : List String)
    (width : c.callee.frame.entry.length = row.length) (same : c.markers row = c.markers written) :
    restoreMarkers (c.markers written) ((c.individuals 0 row).2 ++ extra) = row ++ extra := by
  rw [←same]
  cases h : c.slots? with
  | some fs => simp [CallLayout.markers,CallLayout.individuals,h,restoreMarkers]
  | none =>
    have ordered := grouped_ordered c 0 row h width
    simpa [CallLayout.markers,Callable.argumentFields,h] using ordered.restore extra

end ViveProofs.Parser.Ranges
