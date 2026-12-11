-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Places
import Vive.Surface.Frame.Arguments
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

def supplied (s : State) (sources : String → Option OperandRange) (gap : Expr) (key : String)
    (mode : Expr → String) (byValue := true) : Option Expr := do
  let label := gap.site.token key
  let value ← (suppliedOperand s label (sources key)).toOption
  let requested := mode value
  let mode := operandMode (operandRange? gap) requested
  let value := filledValue value byValue requested
  return if mode.isEmpty then value else .unary (gap.site.token mode) value

inductive Aligned (key : β → String) (supply : β → Option α) : List β → List (Token × α) → List α → Prop
  | done : Aligned key supply [] [] []
  | named (eq : label.text = key f) (rest : Aligned key supply fs labels ys) :
      Aligned key supply (f::fs) ((label,x)::labels) (x::ys)
  | supplied (found : supply f = some x) (rest : Aligned key supply fs labels ys) :
      Aligned key supply (f::fs) labels (x::ys)

theorem Aligned.width (h : Aligned key supply fs labels ys) : ys.length = fs.length := by induction h <;> simp_all

/-- Both readers consume the same ordered overrides. To follow their shared
    traversal it suffices to describe a successful default and exclude extra labels. -/
private theorem picks [Monad m] {supply : β → String → m α} {accept : m (Array α) → Prop}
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
  obtain ⟨_,ys,eq,rest⟩ := picks (accept := fun p => p = Except.ok out) (pick := fun f => (supply f (key f)).toOption)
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
  obtain ⟨_,ys,fixed,eq,order⟩ := picks (accept := fun p => p = Except.ok xs)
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

private theorem aligned {pick : State → β → Option α}
    (used : Reads (placeOverrides omitted labels key supply) s out t)
    (one : ∀ f u x v, Reads (supply f) u x v → v = u ∧ pick u f = some x) :
    t = s ∧ Aligned key (pick s) omitted labels out := by
  unfold placeOverrides at used
  obtain ⟨xs,_,walk,tail⟩ := (reads_bind ..).mp used
  obtain ⟨rfl,rfl⟩ := (reads_pure _).mp tail
  obtain ⟨_,ys,fixed,eq,order⟩ := picks (accept := fun p => Reads p s xs _) (pick := pick s)
    walk (by simp [reads_ite,refused]) (by
      intro f next h
      obtain ⟨x,_,sent,rest⟩ := (reads_bind ..).mp h
      obtain ⟨rfl,chosen⟩ := one _ _ _ _ sent
      exact ⟨x,chosen,rest⟩)
  obtain ⟨rfl,rfl⟩ := (reads_pure _).mp fixed
  exact ⟨rfl,eq.symm ▸ order⟩

def scope (s : State) : Vive.Source.InputGroups := (s.logical.map (·.inputGroups)).getD {}

/-- Resolve qualified input groups before filling any remaining run. -/
def grouped (s : State) (target : Option Vive.Source.LogicalCall) (args : List Expr) (fields : List β)
    (key : β → String) (mode : β → Expr → String) : Except String (List Expr) :=
  groupArguments (scope s) target args fields id (fun _ e => e)
    (fun e m => if m.isEmpty then e else .unary (e.site.token m) e) key mode
    (fun label => if s.cursor.hasPlace label.text then some (s.cursor.placeExpr label) else none)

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

/-- After input groups expand, each override of the remaining range keeps its
    expression and declaration order. Filling the range leaves the state unchanged. -/
theorem ordered_after_groups (site : Token) (given : List Expr) (fields : List β)
    (key : β → String) (mode : β → Expr → String)
    (ok : Reads (expandArguments site given fields key mode byValue target) s out t) :
    ∃ args, grouped s target given fields key mode = .ok args ∧
    ∀ {pre gap post}, (positional args).span (!rangeArgument ·) = (pre,gap::post) →
    t = s ∧ out.length = fields.length ∧ ∃ sources ys,
      operandSources? (operandRange? gap) s.sourceFields target gap.site s.cursor.hasPlace = some sources ∧
      out = pre ++ ys ++ post ∧
      Aligned (inputLabel (inputLabels target) ∘ key) (fun f => supplied s sources gap (key f) (mode f) (byValue f))
        ((fields.drop pre.length).take (fields.length - pre.length - post.length))
        (args.filterMap namedArgument?) ys := by
  unfold expandArguments at ok
  obtain ⟨_,_,get_,ok⟩ := (reads_bind ..).mp ok
  obtain ⟨rfl,rfl⟩ := reads_get.mp get_
  obtain ⟨args,exp,ok⟩ := resolve ok
  refine ⟨args,exp,?_⟩
  intro pre gap post seg
  obtain ⟨bound,ys,fill,eq⟩ := middle seg ok
  obtain ⟨_,_,get_,fill⟩ := (reads_bind ..).mp fill
  obtain ⟨rfl,rfl⟩ := reads_get.mp get_
  split at fill <;> try exact (refused fill).elim
  rename_i sources find
  let selected := fun (q : State) f => supplied q sources gap (key f) (mode f) (byValue f)
  obtain ⟨rfl,order⟩ := aligned (pick := selected) fill (by
    intro f u x v h
    dsimp only at h
    unfold selected supplied
    obtain ⟨_,_,get_,h⟩ := (reads_bind ..).mp h
    obtain ⟨rfl,rfl⟩ := reads_get.mp get_
    dsimp only
    generalize suppliedOperand u (gap.site.token (key f)) (sources (key f)) = choice at h ⊢
    cases choice with
    | error _ => exact (refused h).elim
    | ok _ => cases h; exact ⟨rfl,rfl⟩)
  refine ⟨rfl,?_,sources,_,find,eq,order⟩
  rw [eq,List.length_append,List.length_append,order.width]
  simp only [List.length_take,List.length_drop]
  omega

/-- With no qualified input groups, the positional span is that of the written call. -/
theorem ordered (site : Token) (args : List Expr) (fields : List β) (key : β → String) (mode : β → Expr → String)
    {s : State} (empty : (scope s).widths.isEmpty)
    (seg : (positional args).span (!rangeArgument ·) = (pre,gap::post))
    (ok : Reads (expandArguments site args fields key mode byValue target) s out t) :
    t = s ∧ out.length = fields.length ∧ ∃ sources ys,
      operandSources? (operandRange? gap) s.sourceFields target gap.site s.cursor.hasPlace = some sources ∧
      out = pre ++ ys ++ post ∧
      Aligned (inputLabel (inputLabels target) ∘ key) (fun f => supplied s sources gap (key f) (mode f) (byValue f))
        ((fields.drop pre.length).take (fields.length - pre.length - post.length))
        (args.filterMap namedArgument?) ys := by
  obtain ⟨_,resolved,order⟩ := ordered_after_groups site args fields key mode ok
  simp [grouped,groupArguments,empty] at resolved
  cases resolved
  exact order seg

def framePlace (site : Token) (c : Callable) (s : State) (f : Vive.Source.Formal) : Option FrameActual :=
  if f.name == Vive.Surface.Frame.anonymousResult then none
  else if f.live && !s.cursor.hasPlace f.name then
    ((frameDefaults c)[f.name]?).map (FrameActual.defaultInput site.toSite)
  else some (.place f.name)

/-- Overrides keep their modes and selectors. An absent live input needs
    a declared default. A vacant place can take its name from the frame. -/
theorem frame_ordered (site : Token) (args : List FrameActual) (c : Callable)
    (seg : (args.filter (·.named?.isNone)).span (!FrameActual.range ·) = (pre,gap::post))
    (ok : Reads (forwardFrame site args c) s out t) :
    t = s ∧ out.length = c.frame.formals.length ∧ ∃ ys, out = pre ++ ys ++ post ∧
      Aligned (fun f => inputLabel (inputLabels c.frame.logical) f.name) (framePlace site c s)
        ((c.frame.formals.drop pre.length).take (c.frame.formals.length - pre.length - post.length))
        (args.filterMap FrameActual.named?) ys := by
  obtain ⟨bound,ys,fill,eq⟩ := middle seg ok
  simp only [pure_bind] at fill
  split at fill <;> try exact (refused fill).elim
  split at fill <;> try exact (refused fill).elim
  obtain ⟨rfl,order⟩ := aligned (pick := framePlace site c) fill (by
    intro f u x v h
    unfold forwardRole at h
    split at h <;> try exact (refused h).elim
    obtain ⟨_,_,snapshot,h⟩ := (reads_bind ..).mp h
    obtain ⟨rfl,rfl⟩ := reads_get.mp snapshot
    split at h
    · cases found : (frameDefaults c)[f.name]? with
      | none => simp [found] at h; exact (refused h).elim
      | some n => simp [found] at h; rcases h with ⟨rfl,rfl⟩; simp [framePlace, *]
    · cases h; simp [framePlace, *])
  refine ⟨rfl,?_,ys,eq,order⟩
  rw [eq,List.length_append,List.length_append,order.width]
  simp only [List.length_take,List.length_drop]
  omega
end ViveProofs.Parser.Ranges
