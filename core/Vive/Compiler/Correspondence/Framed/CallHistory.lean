-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Publications
import Vive.Compiler.Correspondence.OperandHistory

/-! An invocation in a concrete framed trace identifies the lexical
    call and its instantiated worker. All the captured scalar values
    arrive in their declared positions in the same observation order. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference
open Frame.Order (Actual Reached Projected)
open Invocation (byReference delivered deliver_ok)

def Invocation.Selects (inv : Invocation) (ctx : Selection.Context) (symbol : String) :=
  ∃ inst, Selection.choose ctx.source.bindings (.ofCall inv.name inv.types []) = some inst ∧
    ctx.linked.selectMethod (.ofCall inv.name inv.types []) = .ok inst ∧ Selection.instanceOf ctx.named symbol = some inst

variable {start : Slots} {s : Frame.Source} {ctx : Selection.Context} {graph : Checked} {q : CheckedProc}
  {b : Body s ctx graph q}

def Invocation.Applied (inv : Invocation) (ctx : Selection.Context) (slots : Slots)
    (name : String) (ts : List Ty) (args : List Nat) (ws : List CallWindow) :=
  inv.Selects ctx name ∧ ts = [] ∧ inv.args = args ∧
    inv.windows.map (windowRead slots) = ws.map (windowRead slots) ∧
    prepareCall slots args inv.windows = prepareCall slots args ws

theorem Body.applied_here (b : Body s ctx graph q)
    (size : start.size = q.decl.slots.length) (visit : Actual graph q policy start pc slots events)
    (at_ : Reached (Frame.Expansion.source b) q i pc) (pred : Projected (Frame.Expansion.source b) q policy start i slots events)
    (call : q.code[pc]? = some (.step (.call n ts args ws) yes no)) :
      ∀ inv : Invocation, b.script.forms[inv.pc]? = some inv.form → inv.pc = i → inv.Applied ctx slots n ts args ws := by
  obtain ⟨_,_,_,site_,coords,ready⟩ := b.call_site size visit at_ call
  intro inv form key
  subst i
  obtain ⟨inst,symbol,_,_,_,_,choice,picked,label,op⟩ := b.schedule.call form pred.authored.live
  obtain ⟨nm,ty,xs,windows⟩ := Operation.call.inj (IR.Instruction.step.inj (Option.some.inj (op.symm.trans site_))).1
  exact ⟨⟨inst,choice,picked,nm ▸ label⟩,ty.symm,xs,windows ▸ coords,windows ▸ ready⟩

theorem Body.applied (b : Body s ctx graph q)
    (size : start.size = q.decl.slots.length) (visit : Actual graph q policy start pc slots events)
    (call : q.code[pc]? = some (.step (.call n ts args ws) yes no)) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧ Projected (Frame.Expansion.source b) q policy start i slots events ∧
      ∀ inv : Invocation, b.script.forms[inv.pc]? = some inv.form → inv.pc = i → inv.Applied ctx slots n ts args ws := by
  obtain ⟨i,at_,pred⟩ := b.ordered.project size visit
  exact ⟨i,at_,pred,b.applied_here size visit at_ pred call⟩

abbrev InvocationPlan.Executes (site : InvocationPlan) (src : Frame.Source) (program : Frame.Order.Program)
    (q : CheckedProc) (inv : Invocation) (n : String) (ts : List Ty) (args : List Nat) (ws : List CallWindow)
    (policy : RunPolicy) (start slots : Slots) (events : List Frame.Order.Event) :=
  site.Targets src program inv ∧ inv.Selects program.context n ∧ ts = [] ∧ inv.args = args ∧
    inv.windows.map (windowRead slots) = ws.map (windowRead slots) ∧
    prepareCall slots args inv.windows = prepareCall slots args ws ∧
    site.Timeline program q inv policy start slots events

/-- At an intermediate instruction, including a refusing one, every
    earlier argument boundary has been visited once by the current
    evaluation. All later boundaries are still pending. -/
theorem Body.Properties.argument_prefix (checked : b.Properties) (plan : readProgram s q.decl.origin = .ok p)
    (size : start.size = q.decl.slots.length) (visit : Actual graph q policy start pc slots events) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧
      ∀ site ∈ p.calls.toList, ∀ inv, site.call b.script = .ok inv →
        Frame.Order.Within (site.stages b.script inv.pc).start inv.pc i →
        site.Prefix (Frame.Expansion.source b) q inv policy start slots events i := by
  obtain ⟨i,at_,history⟩ := b.ordered.project size visit
  refine ⟨i,at_,?_⟩
  intro site mem inv call active
  obtain ⟨_,here,_,_,_,timed,_⟩ := checked.calls p plan site mem
  cases Except.ok.inj (here.symm.trans call)
  exact timed.prefix history active

theorem Body.Properties.invocation (checked : b.Properties) (plan : readProgram s q.decl.origin = .ok p)
    (size : start.size = q.decl.slots.length) (visit : Actual graph q policy start pc slots events)
    (call : q.code[pc]? = some (.step (.call n ts args ws) yes no)) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧ Projected (Frame.Expansion.source b) q policy start i slots events ∧
      ∀ site ∈ p.calls.toList, ∀ inv, site.call b.script = .ok inv → inv.pc = i →
        site.Executes s (Frame.Expansion.source b) q inv n ts args ws policy start slots events := by
  obtain ⟨i,at_,pred,apply_⟩ := b.applied size visit call
  refine ⟨i,at_,pred,?_⟩
  intro site member inv found key
  subst i
  have valid := checked.calls p plan site member
  obtain ⟨tar,types,actual,coords,ready⟩ := apply_ inv (site.form found) rfl
  exact ⟨valid.target found,tar,types,actual,coords,ready,valid.timeline found size pred⟩

namespace InvocationPlan
def Entered (plan : InvocationPlan) (context : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start : Slots) (events : List Frame.Order.Event) (entered : Slots)
    (seen : Nat → Frame.Order.Visit) (i : Nat) (place : String) (fields : InputAccess) : Prop :=
  ∃ f pos slot pc src mode, plan.arguments.formals[i]? = some f ∧ inv.Argument plan.signature f.name pos slot ∧
    Framed.Invocation.input context place fields = .ok (src,mode) ∧
    plan.SampleAt context.script i place fields pc ∧ Projected context q policy start pc (seen pc).slots (seen pc).events ∧
    (seen pc).events <+: events ∧ mode.Initialized (seen pc).slots src ∧
    ∀ v, mode.load (seen pc).slots src = .ok v ↔
      entered[pos]? = some (some (delivered (byReference context.script slot place fields) v))

def Arrived (plan : InvocationPlan) (context : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start : Slots) (events : List Frame.Order.Event) (entered : Slots)
    (seen : Nat → Frame.Order.Visit) : Prop :=
  ∀ (i : Nat) e place fields, plan.arguments.expanded[i]? = some e → plan.arguments.scope.observation e = some (place,fields) →
    plan.Entered context q inv policy start events entered seen i place fields

def Issued (plan : InvocationPlan) (context : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start : Slots) (events : List Frame.Order.Event) (entered : Slots) : Prop :=
  ∃ seen, plan.InOrder context.script seen ∧ plan.Arrived context q inv policy start events entered seen

def Received (plan : InvocationPlan) (context : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start : Slots) (events : List Frame.Order.Event) (entered : Slots) : Prop :=
  ∃ seen, plan.InOrder context.script seen ∧
    ∀ (i : Nat) e place, plan.arguments.expanded[i]? = some e → plan.arguments.scope.word? e = some place →
      plan.Entered context q inv policy start events entered seen i place none

theorem Issued.plain {plan : InvocationPlan} (h : plan.Issued context q inv policy start events entered) :
    plan.Received context q inv policy start events entered := by
  obtain ⟨seen,order,all⟩ := h
  exact ⟨seen,order,fun i e place expr src => all i e place none expr (by simp [PlaceScope.observation,src])⟩

/-- The same ordered visits supply ordinary words and the references
    issued from their owners during argument evaluation. -/
theorem Timeline.arrived {plan : InvocationPlan} {inv : Invocation}
    (timeline : plan.Timeline context q inv policy start out events)
    (ready : prepareCall out inv.args inv.windows = .ok (some (actual,parents))) (callee : CheckedProc) :
    ∃ seen, plan.Staged context q inv policy start out events seen ∧ plan.InOrder context.script seen ∧
      plan.Arrived context q inv policy start events (entrySlots callee actual) seen := by
  obtain ⟨seen,order,sequence_,slots⟩ := timeline
  refine ⟨seen,sequence_,order,?_⟩
  intro i e place fields wrote name
  obtain ⟨x,f,pos,slot,loc,field,key,formal,reads⟩ := slots i e wrote
  obtain ⟨r,read,eq,role⟩ := Arguments.observed wrote loc name
  obtain ⟨src,mode,_,origin,marker,past,pref,init,value,plain⟩ := reads r read
  rw [eq,role] at origin
  rw [key] at formal
  refine ⟨f,pos,slot,position context.script r,src,mode,field,formal,origin,⟨x,r,loc,read,by simp [InputRead.origin,eq,role],marker⟩,past,pref,init,?_⟩
  obtain ⟨_,_,_,_,arg⟩ := formal
  intro v
  rw [eq,role] at value
  rw [←deliver_ok (byReference context.script slot place fields) v,←value]
  exact Frame.prepared_value_iff arg plain ready

theorem Timeline.issued {plan : InvocationPlan} {inv : Invocation}
    (timeline : plan.Timeline context q inv policy start out events)
    (ready : prepareCall out inv.args inv.windows = .ok (some (actual,parents))) (callee : CheckedProc) :
    plan.Issued context q inv policy start events (entrySlots callee actual) := by
  obtain ⟨seen,_,ok⟩ := timeline.arrived ready callee
  exact ⟨seen,ok⟩

/-- A plain word name in the expanded source argument list has a
    lexical read. On successful preflight that value is the callee's
    corresponding input, even after other operands have edited it. -/
theorem Timeline.supplied {plan : InvocationPlan} {inv : Invocation}
    (timeline : plan.Timeline context q inv policy start out events)
    (ready : prepareCall out inv.args inv.windows = .ok (some (actual,parents))) (callee : CheckedProc) :
    plan.Received context q inv policy start events (entrySlots callee actual) := (timeline.issued ready callee).plain

def Member (plan : InvocationPlan) (context : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start : Slots) (events : List Frame.Order.Event) (entered : Slots)
    (seen : Nat → Frame.Order.Visit) (i : Nat) (place : String) (fields : List String) (kind : Frame.Lifetime.Access) :=
  ∃ owner f pos slot pc, Capture.operand context.script place = .ok (.reg owner) ∧
    plan.SampleAt context.script i place (some (kind,fields)) pc ∧
    plan.arguments.formals[i]? = some f ∧ inv.Argument plan.signature f.name pos slot ∧
    Projected context q policy start pc (seen pc).slots (seen pc).events ∧ (seen pc).events <+: events ∧
    (∃ v, FieldLoan.Follows context (seen pc).slots owner fields v kind) ∧
    ∀ v, FieldLoan.Follows context (seen pc).slots owner fields v kind ↔
      entered[pos]? = some (some (delivered (byReference context.script slot place (some (kind,fields))) (kind.supply v)))

theorem Issued.selections {plan : InvocationPlan} (h : plan.Issued context q inv policy start events entered) :
    ∃ seen, plan.InOrder context.script seen ∧
      ∀ (i : Nat) e place fields kind, plan.arguments.expanded[i]? = some e →
        plan.arguments.scope.observation e = some (place,some (kind,fields)) →
        plan.Member context q inv policy start events entered seen i place fields kind := by
  obtain ⟨seen,order,all⟩ := h
  refine ⟨seen,order,?_⟩
  intro i e place fields kind arg source
  obtain ⟨f,pos,slot,pc,src,mode,field,actual,same,marker,trace,pref,init,value⟩ :=
    all i e place _ arg source
  obtain ⟨owner,base,path,orig,layout,rfl,rfl⟩ := Framed.Invocation.input.selected same
  have iff_ v : FieldLoan.Follows context (seen pc).slots owner fields v kind ↔
      (Frame.Lifetime.Mode.selected kind path).load (seen pc).slots (.reg base) = .ok (kind.supply v) := by
    rw [FieldLoan.Follows.read layout,Frame.Lifetime.Mode.load]
    cases readPlace (seen pc).slots base path <;> cases kind <;> simp [Functor.map,Except.map,Frame.Lifetime.Access.supply]
  obtain ⟨x,exists_⟩ := init kind path rfl
  exact ⟨owner,f,pos,slot,pc,orig,marker,field,actual,trace,pref,⟨x,(iff_ x).mpr exists_⟩,fun v => (iff_ v).trans (value _)⟩

/-- An explicitly borrowed field follows its original name path in
    the linked record layout. The issued reference contains the
    value reached along that path when its operand is evaluated. -/
theorem Issued.fields {plan : InvocationPlan} (h : plan.Issued context q inv policy start events entered) :
    ∃ seen, plan.InOrder context.script seen ∧
      ∀ (i : Nat) e place fields, plan.arguments.expanded[i]? = some e → plan.arguments.scope.loan? e = some (place,fields) →
        plan.Member context q inv policy start events entered seen i place fields .loan := by
  obtain ⟨seen,order,all⟩ := h.selections
  exact ⟨seen,order,fun i e place fields arg source => all i e place fields .loan arg (PlaceScope.reference source)⟩

/-- The worker receives the selected value of a declared word field
    at its lexical read, before evaluation of the later arguments. -/
theorem Issued.projected {plan : InvocationPlan} (h : plan.Issued context q inv policy start events entered) :
    ∃ seen, plan.InOrder context.script seen ∧
      ∀ (i : Nat) e place fields, plan.arguments.expanded[i]? = some e → plan.arguments.scope.field? e = some (place,fields) →
        plan.Member context q inv policy start events entered seen i place fields .field := by
  obtain ⟨seen,order,all⟩ := h.selections
  exact ⟨seen,order,fun i e place fields arg source => all i e place fields .field arg (PlaceScope.projected source)⟩

theorem Issued.reference {plan : InvocationPlan}
    (h : plan.Issued context q inv policy start events entered) :
    ∃ seen, plan.InOrder context.script seen ∧
      ∀ (i : Nat) e place owner, plan.arguments.expanded[i]? = some e → plan.arguments.scope.shared? e = some place →
        Capture.operand context.script place = .ok (.reg owner) →
        ∃ f pos slot pc, plan.arguments.formals[i]? = some f ∧ inv.Argument plan.signature f.name pos slot ∧
          Projected context q policy start pc (seen pc).slots (seen pc).events ∧ (seen pc).events <+: events ∧
          ∀ v, readRoot (seen pc).slots owner (FieldLoan.indirect context owner .loan) = .ok v ↔
            entered[pos]? = some (some (.reference v)) := by
  obtain ⟨seen,order,all⟩ := h.fields
  refine ⟨seen,order,?_⟩
  intro i e place owner arg loan root
  obtain ⟨other,f,pos,slot,pc,key,_,field,actual,trace,pref,_,value⟩ := all i e place [] arg (PlaceScope.shared_iff.mp loan)
  cases Except.ok.inj (key.symm.trans root)
  exact ⟨f,pos,slot,pc,field,actual,trace,pref,fun v => FieldLoan.Follows.whole_iff.symm.trans (value v)⟩

/-- A completed local invocation has a concrete worker history that
    begins with the lexical scalar arguments and issued references,
    for either exit. -/
theorem Timeline.worker {plan : InvocationPlan} {inv : Invocation}
    (timeline : plan.Timeline context q inv policy start out events)
    (preflight : prepareCall out inv.args inv.windows = prepareCall out inv.args windows)
    (reply : Frame.Order.Reply context.graph policy (Frame.Order.invocation out n ts inv.args windows) ok slots)
    (target : context.graph.findProc? n = some callee) (ordinary : callee.decl.nativeLeaf = none) :
    ∃ actual parents supply pc returned, prepareCall out inv.args windows = .ok (some (actual,parents)) ∧
      Provider.History context.graph policy supply callee (entrySlots callee actual) pc returned ∧
      callee.code[pc]? = some (.ret ok) ∧ slots = restoreParents parents returned ∧
      plan.Issued context q inv policy start events (entrySlots callee actual) := by
  obtain ⟨a,b,s,j,ys,prep,ran,ret,eq⟩ := reply.worker target ordinary
  exact ⟨a,b,s,j,ys,prep,ran,ret,eq,timeline.issued (preflight.trans prep) callee⟩

/-- Each explicit edit or move of a place passes the contents
    present when invocation starts, after evaluating the argument list.
    The last corresponding exit slot fills that same caller place. -/
def Exchanged (plan : InvocationPlan) (p : Frame.Order.Program) (inv : Invocation) (current entered returned caller : Slots) :=
  ∀ (k : Nat) expr place, plan.arguments.expanded[k]? = some expr → Address.Direct p plan k expr place →
    ∃ f pos slot, plan.arguments.formals[k]? = some f ∧ Address.At inv p plan.signature current.size place f.name pos slot ∧
      entered[pos]? = current[slot]? ∧ Address.Restored inv returned caller slot

/-- For edit and move the entire declared path reaches an opened slot.
    It supplies the corresponding argument at invocation and then
    contains the value of the last reply position targeting that path. -/
theorem Exchanged.fields {plan : InvocationPlan} {inv : Invocation} {k : Nat}
    (reply : plan.Exchanged p inv current entered returned caller)
    (arg : plan.arguments.expanded[k]? = some expr)
    (path_ : Address.Direct p plan k expr (base,keys)) :
    ∃ f pos owner route leaf last, plan.arguments.formals[k]? = some f ∧
      inv.Argument plan.signature f.name pos leaf ∧ Address.ownerSlot p.script base = .ok (.reg owner) ∧
      FieldLoan.Opened p owner keys route leaf ∧ Analysis.ListCounts.Last inv.args leaf last ∧
      (∀ v, FieldLoan.Follows p current owner keys v ↔ entered[pos]? = some (some v)) ∧
      (∀ v, FieldLoan.Follows p caller owner keys v ↔ returned[last]! = some v) := by
  obtain ⟨f,pos,leaf,formal,⟨actual,⟨owner,stored⟩,_⟩,input,last,used,value⟩ := reply _ _ _ arg path_
  obtain ⟨route,ok⟩ := FieldLoan.Opened.of_locate stored.2
  refine ⟨f,pos,owner,route,leaf,last,formal,actual,stored.1,ok,used,?_,?_⟩
  · intro v
    rw [input]
    exact stored.follows
  · intro v
    have read := stored.follows (value := v) (state := caller)
    simpa only [value,Option.some.injEq] using read

theorem Valid.exchange {plan : InvocationPlan} {inv : Invocation}
    (valid : plan.Valid src program q) (call : plan.call program.script = .ok inv)
    (width : current.size = q.decl.slots.length)
    (prep : prepareCall current inv.args inv.windows = .ok (some (actual,parents))) (callee : CheckedProc) (returned : Slots) :
    plan.Exchanged program inv current (entrySlots callee actual) returned
      (restoreArgs (moveArgs current inv.args) inv.args returned) := by
  have marked := valid.address call
  intro k e place arg origin
  obtain ⟨x,f,has,field,key⟩ := plan.arguments.atOperand arg
  obtain ⟨x',pos,slot,at_,_,held⟩ := marked.place arg origin
  cases Option.some.inj (at_.symm.trans has)
  rw [key,←width] at held
  exact ⟨f,pos,slot,field,held,held.exchange callee prep⟩

/-- One concrete worker history supplies the ordinary scalar snapshots
    and the invocation-time values of explicitly marked places. Its
    exit returns to precisely those places in the caller. -/
theorem Valid.worker {plan : InvocationPlan} {inv : Invocation}
    (valid : plan.Valid src program q) (call : plan.call program.script = .ok inv)
    (ran : plan.Executes src program q inv n ts args ws policy start current events)
    (width : current.size = q.decl.slots.length)
    (reply : Frame.Order.Reply program.graph policy (Frame.Order.invocation current n ts args ws) ok slots)
    (target : program.graph.findProc? n = some callee) (ordinary : callee.decl.nativeLeaf = none) :
    ∃ actual parents supply pc returned, prepareCall current args ws = .ok (some (actual,parents)) ∧
      Provider.History program.graph policy supply callee (entrySlots callee actual) pc returned ∧
      callee.code[pc]? = some (.ret ok) ∧ slots = restoreParents parents returned ∧
      plan.Issued program q inv policy start events (entrySlots callee actual) ∧
      plan.Exchanged program inv current (entrySlots callee actual) slots (restoreArgs (moveArgs current args) args slots) := by
  obtain ⟨_,_,_,rfl,_,same,timeline⟩ := ran
  obtain ⟨a,parents,s,j,ys,prep,run,ret,rfl,inputs⟩ := timeline.worker same reply target ordinary
  exact ⟨a,parents,s,j,ys,prep,run,ret,rfl,inputs,valid.exchange call width (same.trans prep) callee (restoreParents parents ys)⟩

end InvocationPlan

end Vive.Compiler.Correspondence.Framed
