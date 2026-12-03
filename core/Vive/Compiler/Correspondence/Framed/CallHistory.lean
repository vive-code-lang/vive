-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Publications
import Vive.Compiler.Correspondence.OperandHistory

/-! An invocation in a concrete framed trace identifies the lexical
    call and its instantiated worker. All the captured scalar values
    arrive in their declared positions in the same observation order. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference
open Frame.Order (Actual Reached Projected)

def Invocation.Selects (inv : Invocation) (ctx : Selection.Context) (symbol : String) :=
  ∃ inst, Selection.choose ctx.source.bindings (.ofCall inv.name inv.types []) = some inst ∧
    ctx.linked.selectMethod (.ofCall inv.name inv.types []) = .ok inst ∧ Selection.instanceOf ctx.named symbol = some inst

variable {start : Slots} {s : Frame.Source} {ctx : Selection.Context} {graph : Checked} {q : CheckedProc}
  {b : Body s ctx graph q}

abbrev InvocationPlan.Executes (site : InvocationPlan) (src : Frame.Source) (program : Frame.Order.Program)
    (q : CheckedProc) (inv : Invocation) (n : String) (ts : List Ty) (args : List Nat) (ws : List CallWindow)
    (policy : RunPolicy) (start slots : Slots) (events : List Frame.Order.Event) :=
  site.Targets src program inv ∧ inv.Selects program.context n ∧ ts = [] ∧ inv.args = args ∧
    inv.windows.map (windowRead slots) = ws.map (windowRead slots) ∧
    prepareCall slots args inv.windows = prepareCall slots args ws ∧
    site.Timeline program q inv policy start slots events

theorem Body.Properties.invocation (checked : b.Properties) (plan : readProgram s q.decl.origin = .ok p)
    (size : start.size = q.decl.slots.length) (visit : Actual graph q policy start pc slots events)
    (call : q.code[pc]? = some (.step (.call n ts args ws) yes no)) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧ Projected (Frame.Expansion.source b) q policy start i slots events ∧
      ∀ site ∈ p.calls.toList, ∀ inv, site.call b.script = .ok inv → inv.pc = i →
        site.Executes s (Frame.Expansion.source b) q inv n ts args ws policy start slots events := by
  obtain ⟨i,at_,pred⟩ := b.ordered.project size visit
  obtain ⟨us,_,_,site_,coords,ready⟩ := b.call_site size visit at_ call
  refine ⟨i,at_,pred,?_⟩
  intro site member inv found key
  subst i
  have valid := checked.calls p plan site member
  obtain ⟨inst,symbol,_,_,_,_,choice,picked,label,op⟩ := b.schedule.call (site.form found) pred.authored.live
  have eq := Option.some.inj (op.symm.trans site_)
  have same := (IR.Instruction.step.inj eq).1
  obtain ⟨nm,ty,xs,windows⟩ := Operation.call.inj same
  exact ⟨valid.target found,⟨inst,choice,picked,nm ▸ label⟩,ty.symm,xs,windows ▸ coords,windows ▸ ready,valid.timeline found size pred⟩

namespace InvocationPlan
def Entered (plan : InvocationPlan) (context : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start : Slots) (events : List Frame.Order.Event) (entered : Slots)
    (seen : Nat → Frame.Order.Visit) (i : Nat) (place : String) (shared : Bool) : Prop :=
  ∃ f pos slot pc src, plan.arguments.formals[i]? = some f ∧ inv.Argument plan.signature f.name pos slot ∧
    Capture.operand context.script place = .ok src ∧ Projected context q policy start pc (seen pc).slots (seen pc).events ∧
    (seen pc).events <+: events ∧
    ∀ v, (inputMode shared).load (seen pc).slots src = .ok v →
      entered[pos]? = some (some v)

def Issued (plan : InvocationPlan) (context : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start : Slots) (events : List Frame.Order.Event) (entered : Slots) : Prop :=
  ∃ seen, plan.InOrder context.script seen ∧
    ∀ (i : Nat) e place shared, plan.arguments.expanded[i]? = some e → plan.arguments.scope.observation e = some (place,shared) →
      plan.Entered context q inv policy start events entered seen i place shared

def Received (plan : InvocationPlan) (context : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start : Slots) (events : List Frame.Order.Event) (entered : Slots) : Prop :=
  ∃ seen, plan.InOrder context.script seen ∧
    ∀ (i : Nat) e place, plan.arguments.expanded[i]? = some e → plan.arguments.scope.word? e = some place →
      plan.Entered context q inv policy start events entered seen i place false

theorem Issued.plain {plan : InvocationPlan} (h : plan.Issued context q inv policy start events entered) :
    plan.Received context q inv policy start events entered := by
  obtain ⟨seen,order,all⟩ := h
  exact ⟨seen,order,fun i e place expr src => all i e place false expr (by simp [PlaceScope.observation,src])⟩

/-- The same ordered visits supply ordinary words and the references
    issued from their owners during argument evaluation. -/
theorem Timeline.issued {plan : InvocationPlan} {inv : Invocation}
    (timeline : plan.Timeline context q inv policy start out events)
    (ready : prepareCall out inv.args inv.windows = .ok (some (actual,parents))) (callee : CheckedProc) :
    plan.Issued context q inv policy start events (entrySlots callee actual) := by
  obtain ⟨seen,order,slots⟩ := timeline
  refine ⟨seen,order,?_⟩
  intro i e place shared wrote name
  obtain ⟨x,f,pos,slot,loc,field,key,formal,reads⟩ := slots i e wrote
  obtain ⟨r,read,eq,role⟩ := Arguments.observed wrote loc name
  obtain ⟨src,origin,past,pref,value,plain⟩ := reads r read
  rw [eq] at origin
  rw [InputRead.mode,role] at value
  rw [key] at formal
  refine ⟨f,pos,slot,position context.script r,src,field,formal,origin,past,pref,?_⟩
  obtain ⟨_,_,_,_,arg⟩ := formal
  intro v got
  exact Frame.prepared_value arg plain (value.trans got) ready

/-- A plain word name in the expanded source argument list has a
    lexical read. On successful preflight that value is the callee's
    corresponding input, even after other operands have edited it. -/
theorem Timeline.supplied {plan : InvocationPlan} {inv : Invocation}
    (timeline : plan.Timeline context q inv policy start out events)
    (ready : prepareCall out inv.args inv.windows = .ok (some (actual,parents))) (callee : CheckedProc) :
    plan.Received context q inv policy start events (entrySlots callee actual) := (timeline.issued ready callee).plain

theorem Issued.reference {plan : InvocationPlan}
    (h : plan.Issued context q inv policy start events entered) :
    ∃ seen, plan.InOrder context.script seen ∧
      ∀ (i : Nat) e place owner, plan.arguments.expanded[i]? = some e → plan.arguments.scope.shared? e = some place →
        Capture.operand context.script place = .ok (.reg owner) →
        ∃ f pos slot pc, plan.arguments.formals[i]? = some f ∧ inv.Argument plan.signature f.name pos slot ∧
          Projected context q policy start pc (seen pc).slots (seen pc).events ∧ (seen pc).events <+: events ∧
          ∀ v, liveAt (seen pc).slots owner = .ok v → entered[pos]? = some (some (.reference v)) := by
  obtain ⟨seen,order,all⟩ := h
  refine ⟨seen,order,?_⟩
  intro i e place owner arg loan root
  obtain ⟨f,pos,slot,pc,src,field,actual,same,trace,pref,value⟩ := all i e place true arg (PlaceScope.reference loan)
  cases Except.ok.inj (same.symm.trans root)
  refine ⟨f,pos,slot,pc,field,actual,trace,pref,fun v eq => value _ ?_⟩
  simp [inputMode,Frame.Lifetime.Mode.load,readPlace,readRoot,eq]
  rfl

/-- A completed local invocation has a concrete worker history that
    begins with the lexical scalar arguments, for either exit. -/
theorem Timeline.worker {plan : InvocationPlan} {inv : Invocation}
    (timeline : plan.Timeline context q inv policy start out events)
    (preflight : prepareCall out inv.args inv.windows = prepareCall out inv.args windows)
    (reply : Frame.Order.Reply context.graph policy (Frame.Order.invocation out n ts inv.args windows) ok slots)
    (target : context.graph.findProc? n = some callee) (ordinary : callee.decl.nativeLeaf = none) :
    ∃ actual parents supply pc returned, prepareCall out inv.args windows = .ok (some (actual,parents)) ∧
      Provider.History context.graph policy supply callee (entrySlots callee actual) pc returned ∧
      callee.code[pc]? = some (.ret ok) ∧ slots = restoreParents parents returned ∧
      plan.Received context q inv policy start events (entrySlots callee actual) := by
  obtain ⟨a,b,s,j,ys,prep,ran,ret,eq⟩ := reply.worker target ordinary
  exact ⟨a,b,s,j,ys,prep,ran,ret,eq,timeline.supplied (preflight.trans prep) callee⟩

/-- Each explicit edit or move of a whole place passes the contents
    present when invocation starts, after evaluating the argument list.
    The last corresponding exit slot fills that same caller place. -/
def Exchanged (plan : InvocationPlan) (script : Frame.Script) (inv : Invocation) (current entered returned caller : Slots) :=
  ∀ (k : Nat) expr place, plan.arguments.expanded[k]? = some expr → Address.direct plan.arguments.scope expr = some place →
    ∃ f pos slot, plan.arguments.formals[k]? = some f ∧ Address.At inv script plan.signature current.size place f.name pos slot ∧
      entered[pos]? = current[slot]? ∧ Address.Restored inv returned caller slot

theorem Valid.exchange {plan : InvocationPlan} {inv : Invocation}
    (valid : plan.Valid src program q) (call : plan.call program.script = .ok inv)
    (width : current.size = q.decl.slots.length)
    (prep : prepareCall current inv.args inv.windows = .ok (some (actual,parents))) (callee : CheckedProc) (returned : Slots) :
    plan.Exchanged program.script inv current (entrySlots callee actual) returned
      (restoreArgs (moveArgs current inv.args) inv.args returned) := by
  have marked := valid.address call
  rw [←width] at marked
  intro k e place arg origin
  obtain ⟨x,f,has,field,key⟩ := plan.arguments.atOperand arg
  obtain ⟨x',pos,slot,at_,_,held⟩ := marked.place arg origin
  cases Option.some.inj (at_.symm.trans has)
  rw [key] at held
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
      plan.Received program q inv policy start events (entrySlots callee actual) ∧
      plan.Exchanged program.script inv current (entrySlots callee actual) slots (restoreArgs (moveArgs current args) args slots) := by
  obtain ⟨_,_,_,rfl,_,same,timeline⟩ := ran
  obtain ⟨a,parents,s,j,ys,prep,run,ret,rfl,inputs⟩ := timeline.worker same reply target ordinary
  exact ⟨a,parents,s,j,ys,prep,run,ret,rfl,inputs,valid.exchange call width (same.trans prep) callee (restoreParents parents ys)⟩

end InvocationPlan

end Vive.Compiler.Correspondence.Framed
