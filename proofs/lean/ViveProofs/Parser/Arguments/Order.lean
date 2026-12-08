-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Places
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

/-- The selected members extend the existing operands in order. Each
    override is used once, and Aligned.width gives the exact arity. -/
theorem group_ordered {fields : List β} {key : β → String} {supply : β → String → Except String α}
    (used : groupMembers key supply fields labels acc = .ok out) :
    ∃ ys, out.toList = acc.toList ++ ys ∧ Aligned key (fun f => (supply f (key f)).toOption) fields labels ys := by
  induction fields generalizing labels acc with
  | nil =>
    cases labels with
    | nil => cases used; exact ⟨[],by simp,.done⟩
    | cons h t => cases h; simp [groupMembers] at used
  | cons f fs ih =>
    cases labels
    case' cons pair rest =>
      obtain ⟨k,value⟩ := pair
      by_cases named : k.text = key f
      · simp [groupMembers,named] at used
        obtain ⟨ys,out_,aligned⟩ := ih used
        exact ⟨value::ys,by simpa using out_,.named named aligned⟩
      simp [groupMembers,named] at used
    case' nil => simp [groupMembers] at used
    all_goals
      cases sent : supply f (key f) with
      | error _ => simp [sent] at used
      | ok x =>
        obtain ⟨ys,out_,aligned⟩ := ih (by simpa [sent] using used)
        exact ⟨x::ys,by simpa using out_,.supplied (by rw [sent]; rfl) aligned⟩

private abbrev Plan (α : Type) := MProd (Array α) (List (Token × α))

private theorem picks {supply : State → β → Option α} {step : β → Plan α → Compile (ForInStep (Plan α))} {fields : List β}
    (read : Reads (forIn fields a step) s z t) (all : z.2 = [])
    (one : ∀ f a u r v, Reads (step f a) u r v →
      ∃ x more, r = .yield ⟨a.1.push x,more⟩ ∧ v = u ∧
        ((a.2 = more ∧ supply u f = some x) ∨ ∃ label, a.2 = (label,x)::more ∧ label.text = key f)) :
    t = s ∧ ∃ ys, z.1.toList = a.1.toList ++ ys ∧ Aligned key (supply s) fields a.2 ys := by
  induction fields generalizing s a with
  | nil => cases read; exact ⟨rfl,[],by simp,by rw [all]; exact .done⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at read
    obtain ⟨_,_,first,rest⟩ := (reads_bind ..).mp read
    obtain ⟨y,_,rfl,rfl,used⟩ := one _ _ _ _ _ first
    obtain ⟨rfl,ys,out,aligned⟩ := ih rest
    refine ⟨rfl,y::ys,by simpa using out,?_⟩
    rcases used with ⟨same,sent⟩ | ⟨label,eq,match_⟩
    · rw [same]; exact .supplied sent aligned
    · rw [eq]; exact .named match_ aligned

private theorem aligned {pick : State → β → Option α}
    (used : Reads (placeOverrides omitted labels key supply) s out t)
    (one : ∀ f u x v, Reads (supply f) u x v → v = u ∧ pick u f = some x) :
    t = s ∧ Aligned key (pick s) omitted labels out := by
  unfold placeOverrides at used
  obtain ⟨⟨all,rest⟩,_,walk,tail⟩ := (reads_bind ..).mp used
  cases rest with
  | cons pair more => cases pair; simp [reads_ite,refused] at tail
  | nil =>
    obtain ⟨same,rfl⟩ := (reads_pure _).mp tail
    obtain ⟨rfl,zs,seen,order⟩ := picks (key:=key) (supply:=pick) walk rfl (by
      intro f a u r v h
      simp only [pure_bind] at h
      split at h
      case' h_1 k value later eq =>
        split at h
        next name =>
          cases h
          exact ⟨value,later,rfl,rfl,.inr ⟨k,eq,beq_iff_eq.mp name⟩⟩
      all_goals
        change Reads (supply f >>= fun x => pure (ForInStep.yield ⟨a.1.push x,a.2⟩)) u r v at h
        obtain ⟨x,b,read_,result⟩ := (reads_bind ..).mp h
        obtain ⟨fixed,chosen⟩ := one _ _ _ _ read_
        obtain ⟨produced,same⟩ := (reads_pure _).mp result
        exact ⟨x,_,produced.symm,same.symm.trans fixed,.inl ⟨rfl,chosen⟩⟩)
    change all.toList = zs at seen
    subst out; subst zs
    exact ⟨rfl,order⟩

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
      operandSources? (operandRange? gap) s.sourceFields = some sources ∧ out = pre ++ ys ++ post ∧
      Aligned key (fun f => supplied s sources gap (key f) (mode f) (byValue f))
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
      operandSources? (operandRange? gap) s.sourceFields = some sources ∧ out = pre ++ ys ++ post ∧
      Aligned key (fun f => supplied s sources gap (key f) (mode f) (byValue f))
        ((fields.drop pre.length).take (fields.length - pre.length - post.length))
        (args.filterMap namedArgument?) ys := by
  obtain ⟨_,resolved,order⟩ := ordered_after_groups site args fields key mode ok
  simp [grouped,groupArguments,empty] at resolved
  cases resolved
  exact order seg

def framePlace (s : State) (f : Vive.Source.Formal) : Option FrameActual :=
  if f.name == Vive.Surface.Frame.anonymousResult || (f.live && !s.cursor.hasPlace f.name) then none else some (.place f.name)

/-- Frame overrides keep their mode and selectors. A forwarded live place
    must be visible. A fresh destination can take its name from the frame. -/
theorem frame_ordered (site : Token) (args : List FrameActual) (c : Callable)
    (seg : (args.filter (·.named?.isNone)).span (!FrameActual.range ·) = (pre,gap::post))
    (ok : Reads (forwardFrame site args c) s out t) :
    t = s ∧ out.length = c.frame.formals.length ∧ ∃ ys, out = pre ++ ys ++ post ∧
      Aligned (·.name) (framePlace s)
        ((c.frame.formals.drop pre.length).take (c.frame.formals.length - pre.length - post.length))
        (args.filterMap FrameActual.named?) ys := by
  obtain ⟨bound,ys,fill,eq⟩ := middle seg ok
  simp only [pure_bind] at fill
  split at fill <;> try exact (refused fill).elim
  split at fill <;> try exact (refused fill).elim
  obtain ⟨rfl,order⟩ := aligned (pick := framePlace) fill (by
    intro f u x v h
    obtain ⟨_,_,allowed,h⟩ := (reads_bind ..).mp h
    unfold Vive.Surface.Frame.requireRole at allowed
    split at allowed <;> try exact (refused allowed).elim
    split at allowed
    · obtain ⟨_,_,get_,valid⟩ := (reads_bind ..).mp allowed
      obtain ⟨rfl,rfl⟩ := reads_get.mp get_
      split at valid <;> try exact (refused valid).elim
      cases valid
      cases h
      simp [framePlace, *]
    · cases allowed; cases h; simp [framePlace, *])
  refine ⟨rfl,?_,ys,eq,order⟩
  rw [eq,List.length_append,List.length_append,order.width]
  simp only [List.length_take,List.length_drop]
  omega
end ViveProofs.Parser.Ranges
