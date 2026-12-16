-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Framed.ChildForward
import Vive.Compiler.Correspondence.Framed.Outputs
import Vive.Compiler.Correspondence.Framed.Protection
import Vive.Compiler.Correspondence.Framed.Staging
import Vive.Core.Check.Arguments

/-! The named scalar inputs at one logical call can all be traced
    back to their original places in one sequence of lexical visits. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference
open Frame.Order (Visit Projected)

theorem Arguments.atOperand {i : Nat} (xs : Arguments) (source : xs.expanded[i]? = some e) :
    ∃ x f, xs.inputs[i]? = some x ∧ xs.formals[i]? = some f ∧ x.formal = f.name := by
  have bound : i < xs.inputs.length := xs.count ▸ (List.getElem?_eq_some_iff.mp source).1
  have fields := congrArg (fun ns : List String => ns[i]?) xs.names
  simp only [List.getElem?_map,List.getElem?_eq_getElem bound] at fields
  obtain ⟨f,found,eq⟩ := Option.map_eq_some'.mp fields.symm
  exact ⟨_,f,List.getElem?_eq_getElem bound,found,eq.symm⟩

namespace InvocationPlan

def SampleAt (plan : InvocationPlan) (script : Frame.Script) (i : Nat) (place : String) (fields : InputAccess) (pc : Nat) :=
  ∃ arg read_, plan.arguments.inputs[i]? = some arg ∧ arg.read? = some read_ ∧ read_.origin = (place,fields) ∧
    Capture.operationAt script read_.first = .ok pc

def reads (plan : InvocationPlan) :=
  plan.arguments.inputs.filterMap (fun x => x.read?.map (x,·))

private theorem member {plan : InvocationPlan} (h : pair ∈ plan.reads) :
    pair.1 ∈ plan.arguments.inputs ∧ pair.1.read? = some pair.2 := by
  obtain ⟨x,mem,hit⟩ := List.mem_filterMap.mp h
  obtain ⟨r,found,rfl⟩ := Option.map_eq_some'.mp hit
  exact ⟨mem,found⟩

def position (s : Frame.Script) (r : InputRead) := (Capture.operationAt s r.first).toOption.getD 0

private theorem position_eq (got : Invocation.resolve s i arg r actual = .ok (c,mode)) :
    position s.script r = c.time false := by
  have h := (Invocation.resolve_source got).2.1
  simp [position,Capture.time,h,Except.toOption]

abbrev Ordered (plan : InvocationPlan) (s : Frame.Script) :=
  plan.reads.Pairwise (fun a b => position s a.2 ≤ position s b.2)

theorem InSequence.ordered {plan : InvocationPlan} (h : plan.InSequence p inv) : plan.Ordered p.script := by
  have all := List.pairwise_map.mp h.2.1.2.2
  unfold Ordered reads
  rw [List.pairwise_filterMap]
  apply List.Pairwise.imp_of_mem _ all
  intro a b hx hy le x left y right
  obtain ⟨r,first,rfl⟩ := Option.map_eq_some'.mp left
  obtain ⟨t,last_,rfl⟩ := Option.map_eq_some'.mp right
  have prev := (h.1 a hx).located.2.2 r first
  have next := (h.1 b hy).located.2.2 t last_
  exact Nat.le_trans prev.2 (Nat.le_trans le next.1)

def Invocation.actuals (i : Invocation) :=
  i.args.zipIdx.map fun (slot,j) => (slot,i.windows.find? (fun (w : CallWindow) => w.position == j))

def Invocation.operation (i : Invocation) : Op := .call i.name i.types i.args i.windows

/-- Project the already selected source identity, including imported workers. -/
def localTarget (src : Frame.Source) (name : String) :=
  (src.slice?.bind (·.entry? name)).getD name

/-- Resolve the lexical call, including inferred parameters and
    method bindings, using the positions in its typed frame. -/
def namedCall (symbol : String) (src : Frame.Source) (p : Frame.Order.Program) (i : Invocation) : Result Op := do
  let (name,spelled) ← src.invocation symbol
  let target := localTarget src name
  let callee ← p.script.scope.resolve p.script.frame.origin target
  let methods := p.context.linked.methods
  let input := p.script.operands.get.val
  let frame := Check.Caller.indexed input.decl input.slots
  let actuals := Invocation.actuals i
  let types ← Check.callTypes callee frame spelled (actuals.map some) methods
  Check.resolveCall {records := p.context.linked.records,procs := p.script.scope.procs} methods frame callee types actuals

def resolved (plan : InvocationPlan) := namedCall plan.symbol

def childWindow? (plan : InvocationPlan) (s : Frame.Script) :=
  plan.arguments.inputs.head?.bind fun x => s.childBounds? s.frame x.actual

abbrev Transfers (plan : InvocationPlan) (src : Frame.Source) (s : Frame.Script) (i : Invocation) :=
  let dest := ChildForward.selected? src plan.symbol
  (dest.isSome = true → (plan.childWindow? s).map (fun w => [0,w.first,w.count]) = some (i.args.take 3)) ∧
  if dest.any (·.childWindows.length == 2) then
    let second := plan.arguments.inputs[1]?
    let window := second.bind fun x => s.childBounds? s.frame x.actual
    plan.signature.sibling? = second.map (·.formal) ∧
      window.map (fun w => [w.first,w.count]) = some ((i.args.drop 3).take 2)
  else plan.signature.sibling? = none

abbrev Targets (plan : InvocationPlan) (src : Frame.Source) (p : Frame.Order.Program) (i : Invocation) :=
  (plan.resolved src p i).toOption = some (Invocation.operation i) ∧ plan.Transfers src p.script i

theorem Targets.child {plan : InvocationPlan} (has : plan.Targets src p inv)
    (forwarded : ChildForward.selected? src plan.symbol = some d) :
    ∃ x w, plan.arguments.inputs.head? = some x ∧ p.script.childBounds? p.script.frame x.actual = some w ∧
      inv.args.take 3 = [0,w.first,w.count] := by
  have check := has.2.1 (by simp [forwarded])
  obtain ⟨w,window,equal⟩ := Option.map_eq_some'.mp check
  obtain ⟨x,head,found⟩ := Option.bind_eq_some.mp window
  exact ⟨x,w,head,found,equal.symm⟩

/-- The second formal shares slot zero. Its own start and count follow
    the first child's coordinates even when the caller reverses the children. -/
theorem Targets.children {plan : InvocationPlan} (has : plan.Targets src p inv)
    (forwarded : ChildForward.selected? src plan.symbol = some d) (two : d.childWindows.length = 2) :
    ∃ l r u v, plan.arguments.inputs.head? = some l ∧ plan.arguments.inputs[1]? = some r ∧
      p.script.childBounds? p.script.frame l.actual = some u ∧ p.script.childBounds? p.script.frame r.actual = some v ∧
      plan.signature.sibling? = some r.formal ∧ inv.args.take 5 = [0,u.first,u.count,v.first,v.count] := by
  obtain ⟨l,u,first,found,head⟩ := has.child forwarded
  have check := has.2.2
  simp only [forwarded,Option.any_some,two,beq_self_eq_true,if_true] at check
  obtain ⟨v,window,tail⟩ := Option.map_eq_some'.mp check.2
  obtain ⟨r,second,bounds⟩ := Option.bind_eq_some.mp window
  refine ⟨l,r,u,v,first,second,found,bounds,by rw [check.1,second]; rfl,?_⟩
  change inv.args.take (3+2) = _
  rw [List.take_add,head,←tail]
  rfl

theorem Targets.selected {plan : InvocationPlan} (has : plan.Targets src p inv) :
    ∃ name spelled target callee types, src.invocation plan.symbol = .ok (name,spelled) ∧
      localTarget src name = target ∧
      p.script.scope.resolve p.script.frame.origin target = .ok callee ∧
      let methods := p.context.linked.methods
      let frame := Check.Caller.ofProc (ValueInputs.bodyScope p.script.frame)
      Check.callTypes callee frame spelled ((Invocation.actuals inv).map some) methods = .ok types ∧
      Check.resolveCall {records := p.context.linked.records,procs := p.script.scope.procs} methods frame callee types
        (Invocation.actuals inv) = .ok (Invocation.operation inv) := by
  have ok : plan.resolved src p inv = .ok (Invocation.operation inv) := by
    have target := has.1
    cases eq : plan.resolved src p inv <;> simp [eq,Except.toOption] at target
    simp [target]
  obtain ⟨⟨name,spelled⟩,origin,h⟩ := Result.bind_ok ok
  obtain ⟨callee,found,h⟩ := Result.bind_ok h
  obtain ⟨ts,types,op⟩ := Result.bind_ok h
  simp only [p.script.operands.get.property,Check.OperandScope.ofProc,Check.Caller.indexed_eq] at types op
  exact ⟨name,spelled,localTarget src name,callee,ts,origin,rfl,found,types,op⟩

def Valid (plan : InvocationPlan) (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) :=
  ∃ i, plan.call p.script = .ok i ∧ plan.Targets src p i ∧ CallOutputs.Valid plan p q i ∧ Address.Complete plan i p q ∧ plan.InSequence p i ∧
    ∀ x ∈ plan.arguments.inputs, Invocation.Holds p q i plan.signature x

theorem Valid.target {plan : InvocationPlan} (v : plan.Valid src p q) (call : plan.call p.script = .ok inv) :
    plan.Targets src p inv := by
  obtain ⟨i,hit,name,_⟩ := v
  cases Except.ok.inj (hit.symm.trans call)
  exact name

theorem Valid.outputs {plan : InvocationPlan} (v : plan.Valid src p q) (call : plan.call p.script = .ok inv) :
    CallOutputs.Valid plan p q inv := by
  obtain ⟨i,hit,_,out,_⟩ := v
  cases Except.ok.inj (hit.symm.trans call)
  exact out

theorem Valid.protection {plan : InvocationPlan} (v : plan.Valid src p q) (call : plan.call p.script = .ok inv) :
    Address.Complete plan inv p q := by
  obtain ⟨i,hit,_,_,addr,_⟩ := v
  cases Except.ok.inj (hit.symm.trans call)
  exact addr

theorem Valid.address {plan : InvocationPlan} (v : plan.Valid src p q) (call : plan.call p.script = .ok inv) :
    Address.Valid plan inv p q := (v.protection call).1

def certify (plan : InvocationPlan) (src : Frame.Source) (sites : Indexed.Sites p q) :
    Result (PLift (plan.Valid src p q)) := do
  match got : plan.call p.script with
  | .error reason => throw reason
  | .ok i =>
    if named : plan.Targets src p i then
      if h : plan.InSequence p i then
        let positions := i.positions plan.signature
        let claims ← Invocation.all sites.pcs i plan.signature positions plan.arguments.inputs
        let outputs ← CallOutputs.check plan sites.checks i
        let addr ← Address.check plan i sites positions rfl
        return ⟨i,got,named,outputs.down,addr.down,h,claims.down⟩
      else throw "argument evaluation can skip or repeat a lexical position"
    else
      discard <| plan.resolved src p i
      throw s!"'{plan.symbol}' differs from the source call to '{i.name}'"

abbrev InOrder (plan : InvocationPlan) (s : Frame.Script) (seen : Nat → Visit) :=
  plan.reads.Pairwise (fun a b => (seen (position s a.2)).events <+: (seen (position s b.2)).events)

def Timeline (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (i : Invocation)
    (policy : RunPolicy) (start out : Slots) (events : List Frame.Order.Event) : Prop :=
  ∃ seen : Nat → Visit,
    plan.InOrder p.script seen ∧ plan.Staged p q i policy start out events seen ∧
    ∀ (k : Nat) e, plan.arguments.expanded[k]? = some e →
      ∃ x f pos slot, plan.arguments.inputs[k]? = some x ∧ plan.arguments.formals[k]? = some f ∧
        x.formal = f.name ∧ i.Argument plan.signature x.formal pos slot ∧ ∀ r, x.read? = some r →
          ∃ src mode, Custody.Owned p q i.pc slot r.place r.access ∧ Framed.Invocation.input p r.place r.access = .ok (src,mode) ∧
            let at_ := position p.script r
            Capture.operationAt p.script r.first = .ok at_ ∧ Projected p q policy start at_ (seen at_).slots (seen at_).events ∧
              (seen at_).events <+: events ∧ mode.Initialized (seen at_).slots src ∧
              liveAt out slot = Invocation.deliver (Invocation.byReference p.script slot r.place r.access) (mode.load (seen at_).slots src) ∧
              ∀ w ∈ i.windows, w.position ≠ pos

/-- Every operand supplied or forwarded to the call has a live formal
    position. At a tracked scalar position, its value at invocation is
    exactly its value when inspected, before subsequent evaluations. -/
theorem Valid.timeline {plan : InvocationPlan} {start : Slots}
    (proof : plan.Valid src p q) (at_ : plan.call p.script = .ok inv) (size : start.size = q.decl.slots.length)
    (visit : Projected p q policy start inv.pc out events) : plan.Timeline p q inv policy start out events := by
  obtain ⟨_,located,_,_,_,staged,ok⟩ := proof
  cases Except.ok.inj (located.symm.trans at_)
  have order := staged.ordered
  obtain ⟨seen,h,times⟩ := staged.2.samples visit
  rw [size] at h
  refine ⟨seen,?_,⟨staged.1,times⟩,?_⟩
  · apply List.Pairwise.imp_of_mem _ order
    intro a b ha hb le
    obtain ⟨_,_,_,left⟩ := ok _ (member ha).1
    obtain ⟨_,_,_,right⟩ := ok _ (member hb).1
    obtain ⟨c,_,got,cv,_⟩ := left _ (member ha).2
    obtain ⟨d,_,found,dv,_⟩ := right _ (member hb).2
    rw [position_eq got,position_eq found] at le ⊢
    exact cv.ordered dv h le
  · intro k e source
    obtain ⟨x,f,actual,formal,name⟩ := plan.arguments.atOperand source
    obtain ⟨j,slot,arg,holds⟩ := ok _ (List.mem_of_getElem? actual)
    refine ⟨x,f,j,slot,actual,formal,name,arg,?_⟩
    intro r obs
    obtain ⟨c,mode,got,cv,preparation,own,plain⟩ := holds r obs
    obtain ⟨key,marker,_⟩ := Invocation.resolve_source got
    refine ⟨c.value,mode,own,key,?_⟩
    rw [position_eq got]
    obtain ⟨past,pre,same⟩ := cv.observed h false
    have arrived := preparation.received h
    rw [same] at arrived
    exact ⟨marker,past,pre,cv.initialized size h,arrived,plain⟩

def all (src : Frame.Source) (sites : Indexed.Sites p q) :
    (xs : List InvocationPlan) → Result (PLift (∀ x ∈ xs, x.Valid src p q)) :=
  Certification.all fun x => (x.certify src sites).mapError (fun e => s!"{x.target.text}: {e}")

end InvocationPlan
end Vive.Compiler.Correspondence.Framed
